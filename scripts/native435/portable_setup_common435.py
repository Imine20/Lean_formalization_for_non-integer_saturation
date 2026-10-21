"""Shared exact-byte inventories and owned Git/version waits for native435 setup.

No compiler, Lake build, cache, patch, clone or network is launched on import.
"""
import datetime
import hashlib
import json
import os
import re
import signal
import stat
import subprocess
import time
from pathlib import Path

ARTIFACT_SUFFIXES = ('.olean', '.olean.server', '.olean.private', '.olean.ir', '.ilean', '.o', '.a')

def need(value, message):
    if not value:
        raise RuntimeError(message)


def utc():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()


def identity(st):
    return (st.st_dev, st.st_ino, st.st_mode, st.st_nlink, st.st_uid,
            st.st_gid, st.st_size, st.st_mtime_ns, st.st_ctime_ns)


def digest(path):
    before = path.lstat()
    need(stat.S_ISREG(before.st_mode), 'Expected regular non-symlink file: ' + str(path))
    h = hashlib.sha256()
    with path.open('rb') as f:
        need(identity(os.fstat(f.fileno())) == identity(before), 'File replaced before read')
        for block in iter(lambda: f.read(4 * 1024 ** 2), b''):
            h.update(block)
        need(identity(os.fstat(f.fileno())) == identity(before), 'File changed while read')
    need(identity(path.lstat()) == identity(before), 'File changed after read')
    return {'path': str(path), 'bytes': before.st_size, 'sha256': h.hexdigest()}


def load(path):
    return json.loads(path.read_bytes().decode('utf-8', errors='strict'))


def save(path, value):
    with path.open('x', encoding='utf-8', newline='\n') as f:
        json.dump(value, f, indent=2)
        f.write('\n')
        f.flush()
        os.fsync(f.fileno())


def start_ticks(pid):
    try:
        return Path('/proc', str(pid), 'stat').read_text().rsplit(')', 1)[1].split()[19]
    except FileNotFoundError:
        return None


def requested_stop(signum, frame):
    raise RuntimeError('Owned setup received signal ' + str(signum))


def command(argv, cwd, job, env, timeout):
    job.mkdir()
    started, tick = utc(), time.monotonic()
    timed_out = False
    error = None
    cleanup_error = None
    sent = []
    with (job / 'stdout').open('xb') as out, (job / 'stderr').open('xb') as err:
        p = subprocess.Popen(argv, cwd=cwd, env=env, stdin=subprocess.DEVNULL,
                             stdout=out, stderr=err, start_new_session=True)
        began = None

        def owned_members():
            members = []
            for entry in Path('/proc').iterdir():
                if not entry.name.isdecimal():
                    continue
                try:
                    fields = (entry / 'stat').read_text().rsplit(')', 1)[1].split()
                except FileNotFoundError:
                    continue
                if int(fields[2]) == p.pid and int(fields[3]) == p.pid:
                    need(began is not None and int(fields[19]) >= int(began),
                         'Refuse signal: group member predates owned session')
                    members.append(int(entry.name))
            return members

        def stop_owned(sig):
            if p.poll() is None:
                need(began is not None and start_ticks(p.pid) == began,
                     'Refuse signal: owned PID start identity unavailable/changed')
                need(os.getpgid(p.pid) == p.pid and os.getsid(p.pid) == p.pid,
                     'Refuse signal: owned process group/session changed')
            elif not owned_members():
                return
            try:
                os.killpg(p.pid, sig)
                sent.append(signal.Signals(sig).name)
            except ProcessLookupError:
                pass

        try:
            began = start_ticks(p.pid)
            save(job / 'IDENTITY.json', {'actual_pid': p.pid, 'start_ticks': began,
                 'start_ticks_missing_because_short_lived': began is None,
                 'owned_session_and_process_group': p.pid, 'argv': argv, 'cwd': str(cwd)})
            p.wait(timeout=timeout)
        except subprocess.TimeoutExpired:
            timed_out = True
            error = 'Owned command timeout'
        except BaseException as exc:
            error = type(exc).__name__ + ': ' + str(exc)
        finally:
            if error is not None:
                try:
                    stop_owned(signal.SIGTERM)
                    try:
                        p.wait(timeout=10)
                    except subprocess.TimeoutExpired:
                        pass
                    if p.poll() is None or owned_members():
                        stop_owned(signal.SIGKILL)
                except BaseException as exc:
                    cleanup_error = type(exc).__name__ + ': ' + str(exc)
            p.wait()
    result = {'schema': 'NATIVE435_DEPENDENCY_GIT_ACTUAL_WAIT_V1', 'argv': argv,
              'cwd': str(cwd), 'actual_pid': p.pid, 'start_ticks': began,
              'actual_exit': p.returncode, 'actual_wait_completed': True,
              'natural_completion': p.returncode == 0 and error is None,
              'timeout': timed_out, 'monitor_error': error, 'cleanup_error': cleanup_error,
              'owned_group_signals_sent': sent, 'UTC_start': started, 'UTC_end': utc(),
              'monotonic_seconds': time.monotonic() - tick,
              'stdout': digest(job / 'stdout'), 'stderr': digest(job / 'stderr')}
    save(job / 'ACTUAL_WAIT.json', result)
    need(result['natural_completion'] and cleanup_error is None, 'Git command did not pass: ' + str(job))
    return result


def source_inventory(root):
    rows = []
    for parent, dirs, files in os.walk(root, followlinks=False):
        dirs[:] = sorted(d for d in dirs if d != '.git')
        need('.lake' not in dirs, 'Dependency archive carries generated Lake artifacts')
        for name in dirs + sorted(files):
            p = Path(parent) / name
            need(not name.endswith(ARTIFACT_SUFFIXES), 'Inherited Lean/native object present')
            if p.is_symlink():
                need(p.resolve(strict=True).is_relative_to(root), 'Dependency symlink escapes package')
                rows.append({'relative': p.relative_to(root).as_posix(), 'symlink': os.readlink(p)})
            elif p.is_file():
                need(not name.endswith(ARTIFACT_SUFFIXES), 'Inherited Lean object present')
                r = digest(p)
                rows.append({'relative': p.relative_to(root).as_posix(), 'bytes': r['bytes'],
                             'sha256': r['sha256'], 'executable': bool(p.stat().st_mode & 0o111)})
    return rows


def real_directory(path):
    path = Path(path)
    need(path.is_absolute() and '..' not in path.parts, 'Canonical absolute Linux path required')
    current = Path(path.anchor)
    for part in path.parts[1:]:
        current = current / part
        need(current.is_dir() and not current.is_symlink(), 'Missing/linked directory route: ' + str(current))
    return path


def within(path, root):
    path = Path(path)
    need(path.is_absolute() and '..' not in path.parts and path.is_relative_to(root),
         'Noncanonical path or write outside selected workspace')
    return path


def make_directory(path, root, fresh=False):
    within(path, root)
    need(not fresh or path != root, 'Fresh output must not equal workspace root')
    real_directory(root)
    current = root
    for part in path.relative_to(root).parts:
        current = current / part
        if not current.exists() and not current.is_symlink():
            current.mkdir()
        else:
            need(not (fresh and current == path), 'Fresh directory already exists')
        need(current.is_dir() and not current.is_symlink(), 'Linked/non-directory output route')
    return path


def task_environment(output):
    base = output / 'environment'
    for name in ('home', 'cache', 'config', 'tmp'):
        (base / name).mkdir(parents=True)
    env = {k: v for k, v in os.environ.items()
           if not k.startswith(('GIT_', 'LEAN_', 'LAKE_', 'ELAN_', 'PYTHON', 'LD_', 'DYLD_'))}
    env.update(HOME=str(base / 'home'), XDG_CACHE_HOME=str(base / 'cache'),
               XDG_CONFIG_HOME=str(base / 'config'), TMPDIR=str(base / 'tmp'),
               TMP=str(base / 'tmp'), TEMP=str(base / 'tmp'), PATH='/usr/bin:/bin',
               GIT_CONFIG_NOSYSTEM='1', GIT_CONFIG_GLOBAL='/dev/null',
               GIT_TERMINAL_PROMPT='0', MATHLIB_NO_CACHE_ON_UPDATE='1',
               PYTHONDONTWRITEBYTECODE='1', PYTHONOPTIMIZE='0')
    return env


def source_and_common(source, source_sha, common_sha):
    need(re.fullmatch(r'[0-9a-f]{64}', source_sha or '') and
         digest(source)['sha256'] == source_sha, 'Selected main Source SHA mismatch')
    common = Path(__file__).resolve()
    need(re.fullmatch(r'[0-9a-f]{64}', common_sha or '') and
         digest(common)['sha256'] == common_sha, 'Selected common Source SHA mismatch')
    return {'main': digest(source), 'common': digest(common)}
