"""Portable owned phases; V5 implementation preserving V4 wait contracts."""
import argparse,ctypes,datetime,hashlib,json,os,re
from pathlib import Path,PurePosixPath,PureWindowsPath
import signal,subprocess,sys,time
IMPLEMENTATION_VERSION=5
def save(p,v):
 with p.open('x',encoding='utf8')as f:json.dump(v,f,indent=2);f.write('\n')
def digest(p):
 h=hashlib.sha256()
 with p.open('rb')as f:
  for data in iter(lambda:f.read(4*1024**2),b''):h.update(data)
 return h.hexdigest()
def mem():
 return int(next(x.split()[1] for x in Path('/proc/meminfo').read_text().splitlines() if x.startswith('MemAvailable:')))*1024
def checked_spec(spec):
 if not isinstance(spec,dict):raise ValueError('Phase spec must be an object')
 if not isinstance(spec.get('name'),str) or not re.fullmatch(r'[A-Za-z0-9_]+',spec['name']):raise ValueError('Invalid phase name')
 if not isinstance(spec.get('argv'),list) or not spec['argv'] or any(not isinstance(x,str) or '\0' in x for x in spec['argv']):raise ValueError('argv must be a nonempty string array')
 if not isinstance(spec.get('cwd'),str) or not spec['cwd'].startswith('/'):raise ValueError('cwd must be an explicit absolute Linux path')
 kind=spec.get('phase_kind','check')
 if kind not in ('build','check','metadata'):raise ValueError('phase_kind must be build/check/metadata')
 extra=spec.get('env',{})
 if not isinstance(extra,dict) or set(extra)-{'PATH','LEAN_ABORT_ON_PANIC','LEAN_NUM_THREADS'}:raise ValueError('Unsupported task-local environment override')
 if any(not isinstance(v,str) or '\0' in v for v in extra.values()):raise ValueError('Environment values must be NUL-free strings')
 if 'PATH' in extra and any(not x.startswith('/') for x in extra['PATH'].split(':')):raise ValueError('Explicit PATH requires nonempty absolute Linux entries')
 if 'LEAN_ABORT_ON_PANIC' in extra and extra['LEAN_ABORT_ON_PANIC']!='1':raise ValueError('Only LEAN_ABORT_ON_PANIC=1 is admitted')
 if 'LEAN_NUM_THREADS' in extra:
  if kind!='build' or not re.fullmatch(r'[1-9][0-9]*',extra['LEAN_NUM_THREADS']) or not 1<=int(extra['LEAN_NUM_THREADS'])<=64:raise ValueError('Explicit LEAN_NUM_THREADS=1..64 is build-only')
 return spec
def proc_row(pid):
 try:fields=(Path('/proc')/str(pid)/'stat').read_text().rsplit(')',1)[1].split()
 except (FileNotFoundError,ProcessLookupError):return None
 return {'pid':int(pid),'state':fields[0],'ppid':int(fields[1]),'pgid':int(fields[2]),'session':int(fields[3]),'start_ticks':fields[19],'RSS_bytes':max(0,int(fields[21]))*os.sysconf('SC_PAGE_SIZE')}
def owned_snapshot(pid,start):
 rows={}
 for entry in Path('/proc').iterdir():
  if entry.name.isdecimal():
   r=proc_row(entry.name)
   if r is not None:rows[r['pid']]=r
 root=rows.get(pid)
 if root is not None and root['start_ticks']!=start:raise RuntimeError('Owned leader identity changed during sample')
 descendants=set();front={pid}
 while front:
  following={n for n,r in rows.items() if r['ppid'] in front and n!=pid}-descendants
  descendants.update(following);front=following
 session={n for n,r in rows.items() if r['session']==pid and int(r['start_ticks'])>=int(start)}
 selected=sorted(descendants|session|({pid} if root is not None else set()))
 members=[rows[n] for n in selected]
 escaped=[r for r in members if r['session']!=pid or r['pgid']!=pid]
 return {'leader_RSS_bytes':0 if root is None else root['RSS_bytes'],'descendant_RSS_bytes':sum(rows[n]['RSS_bytes'] for n in descendants),'owned_session_and_tree_RSS_sum_bytes':sum(r['RSS_bytes'] for r in members),'observed_descendant_count':len(descendants),'owned_process_count':len(members),'owned_members':members,'escaped_session_or_group_members':escaped}
def linux_root(value):
 if not isinstance(value,str) or '\0' in value or '\\' in value:raise ValueError('Linux workspace must be a NUL-free absolute POSIX path')
 p=PurePosixPath(value)
 if not p.is_absolute() or value.startswith('//') or '..' in p.parts or len(p.parts)<2:raise ValueError('Linux workspace must be an explicit non-root absolute POSIX path')
 return p
def wsl_path(value):
 p=PureWindowsPath(str(value))
 if not p.is_absolute() or not re.fullmatch(r'[A-Za-z]:',p.drive):raise ValueError('WSL launcher requires a drive-absolute Windows path; UNC paths are unsupported')
 return '/mnt/'+p.drive[0].lower()+'/'+('/'.join(p.parts[1:]))
def native(spec,workspace_root):
 import resource
 checked_spec(spec)
 C=Path(linux_root(str(workspace_root)))
 if not C.is_dir():raise ValueError('Explicit Linux workspace must already be a directory')
 mirror=None if spec.get('windows_mirror') is None else Path(linux_root(spec['windows_mirror']))
 if mirror is not None and not mirror.is_dir():raise ValueError('Explicit Windows mirror must already be a directory')
 source_sha256=digest(Path(__file__).resolve())
 if mem()<8*1024**3:raise RuntimeError('Less than8GiB guest memory before admission')
 for directory in ('jobs','tmp','cache'):(C/directory).mkdir(parents=True,exist_ok=True)
 job=C/'jobs'/spec['name'];job.mkdir(exist_ok=False)
 env=dict(os.environ)
 for k in ('LEAN_PATH','LEAN_SRC_PATH','LEAN_SYSROOT','LEAN_PLUGIN_PATH'):env.pop(k,None)
 env.update({'TMPDIR':str(C/'tmp'),'TMP':str(C/'tmp'),'TEMP':str(C/'tmp'),'XDG_CACHE_HOME':str(C/'cache'),'LEAN_NUM_THREADS':'1','PYTHONOPTIMIZE':'0','PYTHONDONTWRITEBYTECODE':'1'})
 env.update(spec.get('env',{}))
 def child():
  os.setsid();resource.setrlimit(resource.RLIMIT_STACK,(268435456,268435456))
 started=datetime.datetime.now(datetime.timezone.utc).isoformat();tick=time.monotonic();stopped=False;reason=None
 peak=0;leader_peak=0;descendant_peak=0;final_snapshot=None
 stop_requested=False;term_attempted=False;monitor_error=None;stop_error=None;start=None
 before=resource.getrusage(resource.RUSAGE_CHILDREN)
 with (job/'stdout').open('xb')as out,(job/'stderr').open('xb')as err:
  p=subprocess.Popen(spec['argv'],cwd=spec['cwd'],env=env,stdin=subprocess.DEVNULL,stdout=out,stderr=err,preexec_fn=child)
  proc=Path('/proc')/str(p.pid)
  def stop_owned(message):
   nonlocal stop_requested,term_attempted,stopped,reason,stop_error,start
   stop_requested=True
   if reason is None:reason=message
   if term_attempted or p.poll()is not None:return
   term_attempted=True
   try:
    fields=proc.joinpath('stat').read_text().rsplit(')',1)[1].split()
    observed=fields[19]
    if int(fields[1])!=os.getpid():raise RuntimeError('Cannot establish owned child PPID')
    if start is None:start=observed
    if observed!=start or int(fields[2])!=p.pid or int(fields[3])!=p.pid:raise RuntimeError('Owned identity/PGID/session changed; signal withheld')
    os.killpg(p.pid,signal.SIGTERM);stopped=True
   except Exception as error:stop_error=type(error).__name__+': '+str(error)
  try:
   identity=proc_row(p.pid)
   if identity is None or identity['ppid']!=os.getpid() or identity['pgid']!=p.pid or identity['session']!=p.pid:raise RuntimeError('Initial owned PID/PPID/group/session identity not established')
   start=identity['start_ticks']
   save(job/'IDENTITY.json',dict(identity,argv=spec['argv'],phase_kind=spec.get('phase_kind','check'),effective_LEAN_NUM_THREADS=env['LEAN_NUM_THREADS']))
   print(json.dumps({'phase':spec['name'],'actual_pid':p.pid,'start_ticks':start}),flush=True)
   with (job/'MEMORY.jsonl').open('x',encoding='utf8')as log:
    while p.poll() is None:
     available=mem();snapshot=owned_snapshot(p.pid,start);rss=snapshot['owned_session_and_tree_RSS_sum_bytes']
     peak=max(peak,rss);leader_peak=max(leader_peak,snapshot['leader_RSS_bytes']);descendant_peak=max(descendant_peak,snapshot['descendant_RSS_bytes'])
     log.write(json.dumps(dict(snapshot,elapsed=time.monotonic()-tick,MemAvailable=available))+'\n');log.flush()
     if snapshot['escaped_session_or_group_members']:raise RuntimeError('Owned descendant escaped single admitted process group; no acceptance asserted')
     if available<1280*1024**2 or rss>8*1024**3 or (mirror is not None and (mirror/'STOP_FOR_MEMORY').exists()):
      stop_owned('Owned-memory-budget stop; no acceptance asserted')
     try:p.wait(timeout=1)
     except subprocess.TimeoutExpired:pass
  except BaseException as error:
   monitor_error=type(error).__name__+': '+str(error)
  finally:
   if monitor_error is not None:stop_owned('Native monitor failed; no acceptance asserted')
   rc=p.wait()
   if start is not None:
    try:
     final_snapshot=owned_snapshot(p.pid,start)
     save(job/'FINAL_OWNED_PROCESS_SNAPSHOT.json',final_snapshot)
     if any(r['state'] not in ('Z','X') for r in final_snapshot['owned_members']):
      if monitor_error is None:monitor_error='Owned process remained after leader wait; no acceptance asserted'
    except BaseException as error:
     if monitor_error is None:monitor_error=type(error).__name__+': '+str(error)
 after=resource.getrusage(resource.RUSAGE_CHILDREN)
 natural=rc==0 and not stop_requested and not stopped and monitor_error is None and stop_error is None
 runner_exit=rc if rc>=0 else 128-rc
 if not natural and runner_exit==0:runner_exit=1
 value={'schema':'MIGRATE435_NATIVE_ACTUAL_WAIT_V4','implementation_version':IMPLEMENTATION_VERSION,'Source_sha256':source_sha256,'workspace_root':str(C),'windows_mirror':None if mirror is None else str(mirror),'phase':spec['name'],'actual_pid':p.pid,'start_ticks':start,'actual_exit':rc,'runner_exit':runner_exit,'natural_wait':True,'natural_completion':natural,'resource_stop_requested':stop_requested,'resource_stop_sent':stopped,'TERM_attempted_at_most_once':term_attempted,'stop_reason':reason,'monitor_error':monitor_error,'stop_error':stop_error,'UTC_start':started,'UTC_end':datetime.datetime.now(datetime.timezone.utc).isoformat(),'monotonic_seconds':time.monotonic()-tick,'maximum_sampled_owned_tree_RSS_sum_bytes':peak,'maximum_sampled_leader_RSS_bytes':leader_peak,'maximum_sampled_descendant_RSS_bytes':descendant_peak,'RSS_sum_is_not_unique_physical_memory':True,'phase_kind':spec.get('phase_kind','check'),'effective_LEAN_NUM_THREADS':env['LEAN_NUM_THREADS'],'final_owned_snapshot':final_snapshot,'rusage_max_child_RSS_KiB':after.ru_maxrss,'user_seconds':after.ru_utime-before.ru_utime,'system_seconds':after.ru_stime-before.ru_stime,'stdout_sha256':digest(job/'stdout'),'stderr_sha256':digest(job/'stderr')}
 save(job/'ACTUAL_WAIT.json',value)
 if mirror is not None:save(mirror/'NATIVE_ACTUAL_WAIT.json',value)
 print(json.dumps(value),flush=True);return runner_exit
def windows(spec,workspace_root,output_root):
 checked_spec(spec)
 workspace_root=linux_root(str(workspace_root))
 output_root=Path(output_root)
 if not output_root.is_absolute():raise ValueError('Windows output root must be an explicit absolute path')
 source_sha256=digest(Path(__file__).resolve())
 class Mem(ctypes.Structure):
  _fields_=[('length',ctypes.c_ulong),('load',ctypes.c_ulong),
   ('totalPhysical',ctypes.c_ulonglong),('availablePhysical',ctypes.c_ulonglong),
   ('totalCommit',ctypes.c_ulonglong),('availableCommit',ctypes.c_ulonglong),
   ('totalVirtual',ctypes.c_ulonglong),('availableVirtual',ctypes.c_ulonglong),
   ('extended',ctypes.c_ulonglong)]
 if ctypes.sizeof(Mem)!=64:raise RuntimeError('Windows MEMORYSTATUSEX must be exactly64bytes before launch')
 name=spec['name'];assert name.replace('_','').isalnum()
 output_root.mkdir(parents=True,exist_ok=True)
 out=output_root/(name+'_launch001');out.mkdir(exist_ok=False)
 spec=dict(spec,windows_mirror=wsl_path(out.resolve()))
 selected=out/'SPEC.json';save(selected,spec)
 linuxscript=wsl_path(Path(__file__).resolve())
 linuxspec=wsl_path(selected.resolve())
 cmd=['wsl.exe','-d','Ubuntu','--exec','/usr/bin/env','PYTHONOPTIMIZE=0','/usr/bin/python3','-B',linuxscript,'--native','--workspace-root',str(workspace_root),linuxspec]
 tick=time.monotonic();monitor_error=None;marker_error=None;stop_requested=False
 with (out/'stdout').open('xb')as stdout,(out/'stderr').open('xb')as stderr:
  p=subprocess.Popen(cmd,stdin=subprocess.DEVNULL,stdout=stdout,stderr=stderr)
  def mark_stop(message):
   nonlocal stop_requested,marker_error
   stop_requested=True
   try:
    with(out/'STOP_FOR_MEMORY').open('x',encoding='utf8')as f:f.write(message+'\n')
   except FileExistsError:pass
   except Exception as error:marker_error=type(error).__name__+': '+str(error)
  try:
   save(out/'WINDOWS_PID.json',{'actual_pid':p.pid,'argv':cmd})
   print(json.dumps({'phase':name,'actual_WSL_pid':p.pid}),flush=True)
   with (out/'HOST_MEMORY.jsonl').open('x',encoding='utf8')as log:
    while p.poll()is None:
     m=Mem();m.length=ctypes.sizeof(m)
     if not ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(m)):raise RuntimeError('Host memory sample failed')
     row={'elapsed':time.monotonic()-tick,'availablePhysical':m.availablePhysical,'availableCommit':m.availableCommit};log.write(json.dumps(row)+'\n');log.flush()
     if min(m.availablePhysical,m.availableCommit)<1536*1024**2 and not stop_requested:
      mark_stop('Only the owned native process group may stop for host memory pressure.')
     try:p.wait(timeout=1)
     except subprocess.TimeoutExpired:pass
  except BaseException as error:
   monitor_error=type(error).__name__+': '+str(error)
  finally:
   if monitor_error is not None:mark_stop('Windows monitor failed; only this owned native phase may stop; no acceptance asserted.')
   rc=p.wait()
 natural=rc==0 and not stop_requested and monitor_error is None and marker_error is None
 runner_exit=rc
 if not natural and runner_exit==0:runner_exit=1
 value={'schema':'MIGRATE435_WINDOWS_ACTUAL_WAIT_V4','implementation_version':IMPLEMENTATION_VERSION,'workspace_root':str(workspace_root),'phase':name,'actual_pid':p.pid,'actual_exit':rc,'runner_exit':runner_exit,'actual_wait_completed':True,'natural_completion':natural,'signals_sent':False,'native_stop_requested_by_marker':stop_requested,'monitor_error':monitor_error,'marker_error':marker_error,'monotonic_seconds':time.monotonic()-tick,'Source_sha256':source_sha256}
 save(out/'ACTUAL_WAIT.json',value);print(json.dumps(value),flush=True);return runner_exit
def main():
 parser=argparse.ArgumentParser(description=__doc__)
 parser.add_argument('--native',action='store_true',help='Run directly on native Linux without a Windows mirror')
 parser.add_argument('--workspace-root',required=True,help='Existing absolute Linux task directory containing jobs/tmp/cache')
 parser.add_argument('--output-root',help='Explicit absolute Windows directory for fresh launch reports (Windows mode only)')
 parser.add_argument('spec',type=Path,help='Phase JSON with explicit argv/cwd and restricted task-local env')
 args=parser.parse_args()
 workspace_root=linux_root(args.workspace_root)
 spec=json.loads(args.spec.read_bytes())
 if args.native:
  if not sys.platform.startswith('linux'):parser.error('--native requires Linux')
  if args.output_root is not None:parser.error('--output-root is Windows-only; native waits are written under workspace/jobs/PHASE')
  return native(spec,workspace_root)
 if os.name!='nt':parser.error('Use --native on Linux')
 if args.output_root is None:parser.error('--output-root is required for Windows launch mode')
 return windows(spec,workspace_root,args.output_root)
if __name__=='__main__':raise SystemExit(main())
