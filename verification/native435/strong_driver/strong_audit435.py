#!/usr/bin/env python3
"""Native435 fresh strong audit: discover, independently freeze, then accept.
No historical proof or PROJECT-object reuse; Linux Python; one official kernel.
"""
import argparse
import datetime
import hashlib
import json
import os
import re
from pathlib import Path
import resource
import signal
import stat
import subprocess
import sys
import time

ROOT = None
AUDIT = None
STACK = 256 * 1024 * 1024
GIB = 1024 ** 3
CLAIMED_OUTPUT = None
NAMESPACE_EXTRA_ROOTS = []
HOST_STOP_MARKER = None
TASK_CLEAN_INPUT_CACHE = False
TASK_CACHE_CONTENT_ROOTS = ()
TASK_CACHE_WORKSPACE_ROOT = None
LEAN_NAMES = ['Native435ScopeContract', 'RawOLeanReconciliation', 'RawOLeanClosure',
              'OfficialReplayModuleBatches', 'ReplayControlsAndAxioms753', 'ProjectionReferenceV2',
              'ImportedRawReachableV2', 'Std3Containment', 'SingleEnvironmentRaw',
              'CanonicalCompleteWitness', 'SingleEnvironmentContext', 'PortableOwnerKernel',
              'Operator30PartsProbe', 'FullImportedBody', 'Native435Discover']
MAINS = ['SingleEnvironmentContext', 'PortableOwnerKernel', 'Operator30PartsProbe',
         'FullImportedBody', 'Native435Discover']

def need(value, message):
    if not value:
        raise RuntimeError(message)



def read(path):
    p = Path(path)
    need(p.stat().st_size <= 512 * 1024 ** 2, "Oversized JSON: " + str(p))
    if not TASK_CLEAN_INPUT_CACHE:
        return json.loads(p.read_text(encoding="utf-8"))
    # Match Path.read_text exactly: strict UTF-8, text mode, universal newlines.
    with p.open("r", encoding="utf-8") as stream:
        value = json.loads(stream.read())
        task_clean_input_cache(stream, p)
        return value



def save(path, obj):
    p = Path(path)
    p.parent.mkdir(parents=True, exist_ok=True)
    with p.open("x", encoding="utf-8", newline="\n") as stream:
        json.dump(obj, stream, ensure_ascii=False, indent=2)
        stream.write("\n")



def sha(path):
    value = hashlib.sha256()
    with Path(path).open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            value.update(block)
        task_clean_input_cache(stream, path)
    return value.hexdigest()



def ref(path):
    p = Path(path).resolve(strict=True)
    return {"path": str(p), "sha256": sha(p), "bytes": p.stat().st_size}



def utc():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()



def typed_key(value):
    need(isinstance(value, list), "Name is not structural JSON")
    if len(value) == 1:
        need(value == ["anonymous"], "Invalid anonymous Name")
    else:
        need(len(value) == 3 and value[0] in ("str", "num"), "Invalid Name constructor")
        typed_key(value[1])
        need(isinstance(value[2], str) if value[0] == "str" else type(value[2]) is int and value[2] >= 0,
             "Invalid Name payload")
    return json.dumps(value, ensure_ascii=False, separators=(",", ":"))



def names(values):
    result = {typed_key(x) for x in values}
    need(len(result) == len(values), "Repeated structural typed Name")
    return result



def pins(paths):
    result = {}
    for path in paths:
        p = Path(path).resolve(strict=True)
        h = sha(p)
        need(str(p) not in result or result[str(p)] == h, "Conflicting physical input")
        result[str(p)] = h
    return result



def unchanged(expected):
    return [p for p, h in expected.items() if not Path(p).is_file() or sha(p) != h]



def namespace(roots):
    """Catch added parts and changed physical lookup routes, as well as removals."""
    result = {}
    for root in list(roots) + NAMESPACE_EXTRA_ROOTS:
        if not Path(root).exists():
            result[str(root)] = ['absent_root']
            continue
        for path in sorted(Path(root).rglob("*")):
            st = path.lstat()
            result[str(path)] = [str(path.resolve(strict=True)), st.st_dev, st.st_ino,
                                 st.st_size, st.st_mtime_ns, path.is_symlink(),
                                 'directory' if path.is_dir() else 'file' if path.is_file() else 'other']
    return result



def task_cache_advice_scope(path, size):
    """Only selected ROOT/runtime content, or >=8MiB within this selected build task."""
    return (any(path == root or root in path.parents for root in TASK_CACHE_CONTENT_ROOTS) or
            (TASK_CACHE_WORKSPACE_ROOT is not None and size >= 8 * 1024 ** 2 and
             (path == TASK_CACHE_WORKSPACE_ROOT or TASK_CACHE_WORKSPACE_ROOT in path.parents)))


def task_clean_input_cache(stream, path):
    """Read-only hint on this fully read fd; errors fail closed, never global cache control."""
    if not TASK_CLEAN_INPUT_CACHE:
        return
    fd = stream.fileno()
    before = os.fstat(fd)
    actual = Path(os.readlink('/proc/self/fd/%d' % fd)).resolve(strict=True)
    if not task_cache_advice_scope(actual, before.st_size):
        return
    fields = ('st_dev', 'st_ino', 'st_mode', 'st_nlink', 'st_uid', 'st_gid',
              'st_size', 'st_mtime_ns', 'st_ctime_ns')
    signature = lambda value: tuple(getattr(value, field) for field in fields)
    need(stat.S_ISREG(before.st_mode) and actual == Path(path).resolve(strict=True) and
         signature(actual.stat()) == signature(before), 'Task cache input fd/path identity differs')
    os.posix_fadvise(fd, 0, 0, os.POSIX_FADV_DONTNEED)
    need(signature(os.fstat(fd)) == signature(before) and signature(actual.stat()) == signature(before),
         'Task cache input identity changed during read-only advice')


def memory_available():
    data = Path("/proc/meminfo").read_text(encoding="ascii")
    return int(next(x.split()[1] for x in data.splitlines() if x.startswith("MemAvailable:"))) * 1024



def start_ticks(pid):
    data = Path("/proc/%d/stat" % pid).read_text(encoding="ascii")
    return int(data[data.rfind(")") + 2:].split()[19])



def run_child(label, argv, work, env, minimum_memory):
    """Actual wait4/rusage, owned PID, child-only 256MiB stack; never retries."""
    need(HOST_STOP_MARKER is None or not os.path.lexists(HOST_STOP_MARKER),
         'Host stop marker already present before ' + label)
    need(memory_available() >= minimum_memory, "Insufficient memory before " + label)
    work = Path(work)
    work.mkdir(parents=True, exist_ok=False)
    save(work / "JOB_SPEC.json", {"label": label, "argv": argv, "cwd": str(ROOT),
         "LEAN_PATH": env["LEAN_PATH"], "stack_soft_bytes_requested": STACK,
         "frozen_scope_contract": (ref(env['AUDIT435_FROZEN_SCOPE_CONTRACT'])
             if 'AUDIT435_FROZEN_SCOPE_CONTRACT' in env else None),
         "host_stop_marker": str(HOST_STOP_MARKER) if HOST_STOP_MARKER is not None else None})
    def setup():
        soft, hard = resource.getrlimit(resource.RLIMIT_STACK)
        if hard != resource.RLIM_INFINITY and hard < STACK:
            raise RuntimeError("Child stack hard limit below256MiB")
        resource.setrlimit(resource.RLIMIT_STACK, (max(soft, STACK) if soft != resource.RLIM_INFINITY else soft, hard))
        os.setsid()
    began, began_utc = time.monotonic(), utc()
    stopped = False
    term_attempted, term_sent, stop_reason, term_identity = False, False, None, None
    with (work / "stdout").open("xb") as stdout, (work / "stderr").open("xb") as stderr:
        proc = subprocess.Popen(argv, cwd=ROOT, env=env, stdin=subprocess.DEVNULL,
                                stdout=stdout, stderr=stderr, preexec_fn=setup)
        ticks = start_ticks(proc.pid)
        save(work / "LINUX_PID.json", {"pid": proc.pid, "start_ticks": ticks, "argv": argv})
        def stop_owned(reason):
            nonlocal stopped, term_attempted, term_sent, stop_reason, term_identity
            stopped = True
            if stop_reason is None:
                stop_reason = reason
            if term_attempted:
                return
            term_attempted = True
            try:
                data = Path('/proc/%d/stat' % proc.pid).read_text(encoding='ascii')
                fields = data[data.rfind(')') + 2:].split()
                observed = {'pid': proc.pid, 'start_ticks': int(fields[19]), 'ppid': int(fields[1]),
                            'pgid': int(fields[2]), 'session': int(fields[3])}
                need(observed == {'pid': proc.pid, 'start_ticks': ticks, 'ppid': os.getpid(),
                                  'pgid': proc.pid, 'session': proc.pid},
                     'Refuse TERM: owned child PID/start/parent/group/session identity differs')
                term_identity = observed
                os.killpg(proc.pid, signal.SIGTERM)
                term_sent = True
            except (FileNotFoundError, ProcessLookupError):
                # The exact child may have just exited; its actual wait below remains authoritative.
                pass
        limit = None
        monitor_error = None
        try:
            while True:
                waited, status, usage = os.wait4(proc.pid, os.WNOHANG)
                if waited:
                    code = os.WEXITSTATUS(status) if os.WIFEXITED(status) else -os.WTERMSIG(status)
                    proc.returncode = code
                    break
                try:
                    data = Path("/proc/%d/limits" % proc.pid).read_text(encoding="ascii")
                    limit = next(x for x in data.splitlines() if x.startswith("Max stack size"))
                    soft = limit.split()[3]
                    need(soft == "unlimited" or int(soft) >= STACK, "Actual child stack below256MiB")
                except FileNotFoundError:
                    pass
                host_stop = HOST_STOP_MARKER is not None and os.path.lexists(HOST_STOP_MARKER)
                if not stopped and (host_stop or memory_available() < GIB):
                    stop_owned('host_stop_marker' if host_stop else 'guest_available_memory_below_1GiB')
                time.sleep(0.25)
        except BaseException as error:
            monitor_error = type(error).__name__ + ": " + str(error)
            if proc.returncode is None:
                try:
                    stop_owned('monitor_exception')
                except BaseException as cleanup_error:
                    monitor_error += '; stop_error=' + type(cleanup_error).__name__ + ': ' + str(cleanup_error)
                _, status, usage = os.wait4(proc.pid, 0)
                code = os.WEXITSTATUS(status) if os.WIFEXITED(status) else -os.WTERMSIG(status)
                proc.returncode = code
    wait = {"schema": "PUBLIC_FRESH_NATIVE_ACTUAL_WAIT_V1", "label": label, "argv": argv,
            "pid": proc.pid, "start_ticks": ticks, "UTC_start": began_utc, "UTC_end": utc(),
            "monotonic_elapsed_seconds": time.monotonic() - began, "actual_exit": code,
             "natural_wait": True, "natural_completion": code >= 0, "resource_stop_sent": term_sent,
             "resource_stop_requested": stopped, "stop_reason": stop_reason,
             "host_stop_requested": stop_reason == 'host_stop_marker',
             "guest_memory_stop_requested": stop_reason == 'guest_available_memory_below_1GiB',
             "monitor_exception_stop_requested": stop_reason == 'monitor_exception',
             "TERM_attempts": int(term_attempted), "TERM_signals_sent": int(term_sent), "TERM_identity": term_identity,
             "host_stop_marker": str(HOST_STOP_MARKER) if HOST_STOP_MARKER is not None else None,
            "actual_stack_limit_line": limit, "monitor_error": monitor_error, "max_rss_KiB": usage.ru_maxrss,
            "user_seconds": usage.ru_utime, "system_seconds": usage.ru_stime,
            "stdout_sha256": sha(work / "stdout"), "stderr_sha256": sha(work / "stderr")}
    save(work / "ACTUAL_WAIT.json", wait)
    need(code == 0 and not stopped and monitor_error is None, "Actual child failed: " + label + "; see " + str(work))
    return ref(work / "ACTUAL_WAIT.json")



def view(reference, modules):
    need(reference["module_order"] == modules, "Actual reference scope differs")
    raw, owned = names(reference["typed_raw_names"]), names(reference["typed_owned_names"])
    stored, v2 = names(reference["typed_stored_closure_names"]), names(reference["typed_V2_closure_names"])
    need(owned <= raw and stored == v2, "Typed RAW/stored/V2 partition differs")
    catalog = reference["typed_occurrence_catalog"]
    seen, display, inverse = set(), {}, {}
    for row in catalog:
        key, text = typed_key(row["typed_name"]), row["name"]
        need(row["module"] in modules and row["duplicate"] is (key in seen), "Occurrence duplicate/module differs")
        need(key not in display or display[key] == text, "Typed/display mismatch")
        need(text not in inverse or inverse[text] == key, "Display loses structural Name identity")
        seen.add(key); display[key] = text; inverse[text] = key
    need(seen == raw and len(raw) == reference["raw_unique"] and len(catalog) == reference["raw_occurrences"] and sum(x["duplicate"] for x in catalog) == reference["duplicate_occurrences"], "Actual complete RAW inventory differs")
    need(len(owned) == reference["kernel_owned"] and len(stored) == reference["stored_closure_names"], "Actual typed counts differ")
    return {"raw": raw, "owned": owned, "v2": v2, "stored": stored, "catalog": catalog, "display": display, "inverse": inverse}



def check_projections(reference_dir, kernel_dir):
    for name in ("v1-names.txt", "v2-names.txt", "v2-minus-v1-names.txt", "projection-added-edges.txt"):
        need((reference_dir / "projection" / name).read_bytes() == (kernel_dir / "projection" / name).read_bytes(), "Original/returned projection differs: " + name)



def native_project_result(reference, kernel, current, manifest):
    for name in ("id", "module_order", "raw_unique", "raw_occurrences", "duplicate_occurrences", "kernel_owned", "typed_raw_names", "typed_owned_names", "typed_occurrence_catalog", "typed_stored_closure_names", "typed_V2_closure_names"):
        need(kernel[name] == reference[name], "Original/returned field differs: " + name)
    for name in ("single_full_imported_environment_no_prior_reference_imports", "all_transitive_PROJECT_base_occurrences_have_earlier_replay_certificates", "all_earlier_boundary_closures_contained_in_W_bound_certificates", "base_before_replay_all_required_complete_literal_W_pass", "official_kernel_every_local_RAW_and_every_duplicate_accounted", "returned_fullCI_safe_total_Std3_containment_V1V2", "original_equals_W_equals_actual_returned_fullCI", "positive_negative_literal_controls", "current_RAW_canonical_ordinary_complete_parts_matched", "returned_required_owned_or_retained_base_literal_CI_coverage"):
        need(kernel[name] is True, "Executed native strong gate absent: " + name)
    base, required = names(kernel["typed_base_boundary_names"]), names(kernel["typed_post_required_names"])
    need(required == current["v2"] | base and not (base & current["owned"]) and required <= base | current["owned"], "Post-required fullCI transitivity differs")
    need(kernel["post_literal_base_retention_checks"] == len(base) and kernel["post_required_owned_names"] == len(required & current["owned"]) and kernel["post_required_base_names"] == len(required & base), "Actual fullCI retention coverage differs")
    need(kernel["aliases"] == [] and kernel["post_global_W_scan_performed"] is False and kernel["pre_base_global_witness"]["modules"] == manifest["module_count"] and kernel["pre_base_global_witness"]["parts"] == manifest["part_count"], "Alias or complete W scope mismatch")
    need(current["v2"] - current["owned"] <= base and kernel["kernel_owned"] + kernel["certified_existing_external"] == kernel["raw_unique"], "Uncertified nonlocal RAW/closure")



def fresh_certificate(cid, sequence, modules, reference_path, kernel_path, ref_wait, kernel_wait, manifest):
    return {"id": cid, "sequence": sequence, "module_order": modules,
            "genuine_closed_kernel_certificate": True, "genuine_original_W_reference_certificate": True,
            "canonical_manifest_sha256": manifest["manifest_identity"],
            "witness_reference_linux": str(reference_path), "witness_reference": str(reference_path),
            "witness_reference_sha256": sha(reference_path), "kernel_result": str(kernel_path),
            "kernel_result_sha256": sha(kernel_path), "actual_reference_wait": ref_wait,
            "actual_kernel_wait": kernel_wait, "fresh_same_run": True}



def local_path(value):
    """Read an actual Windows-parent build receipt from its corresponding WSL mount."""
    value = str(value)
    if len(value) >= 3 and value[1] == ":" and value[2] in ("/", "\\"):
        return Path("/mnt/" + value[0].lower() + "/" + value[3:].replace("\\", "/"))
    return Path(value)



def verified_reference(item, label, parse=True):
    need(isinstance(item, dict) and isinstance(item.get("path"), str)
         and isinstance(item.get("sha256"), str) and len(item["sha256"]) == 64,
         "Missing exact reference: " + label)
    path = local_path(item["path"]).resolve(strict=True)
    need(path.is_file() and sha(path) == item["sha256"], "Changed reference: " + label)
    return path, read(path) if parse else None





def inside(path, root):
    p, r = Path(path).resolve(strict=True), Path(root).resolve(strict=True)
    need(p == r or r in p.parents, 'Path escaped selected root: ' + str(path))
    return p


def packet_inputs(path, expected_sha, role):
    path = Path(path).resolve(strict=True)
    need(re.fullmatch('[0-9a-f]{64}', expected_sha) and sha(path) == expected_sha,
         'Wrong independently selected ' + role + ' packet')
    packet = read(path)
    table = packet['file_pins']
    need(isinstance(table, dict) and table, 'Empty ' + role + ' packet')
    inputs = [path]
    for rel, pin in table.items():
        need(not Path(rel).is_absolute() and '..' not in Path(rel).parts, 'Unsafe packet path')
        p = inside(path.parent / rel, path.parent)
        need(p.is_file() and p.stat().st_size == pin['bytes'] and sha(p) == pin['sha256'],
             role + ' payload changed: ' + rel)
        inputs.append(p)
    return packet, inputs


def source_inputs(args):
    lean, lp = packet_inputs(args.lean_source_packet, args.reviewed_lean_source_packet_sha256, 'Lean audit')
    driver, dp = packet_inputs(args.driver_source_packet, args.reviewed_driver_source_packet_sha256, 'Python driver')
    selected = {Path(p).name: p for p in lp if str(p).endswith('.lean')}
    need(set(selected) == {n + '.lean' for n in LEAN_NAMES}, 'Not the complete fifteen reviewed Lean tools')
    need(all(Path(selected[n + '.lean']).parent == AUDIT for n in LEAN_NAMES), 'Lean Source root differs')
    need(Path(__file__).resolve() in dp, 'Executed Python Source omitted by selected packet')
    need(lean['target_Lean_version'] == '4.35.0' and driver['target_Lean_version'] == '4.35.0',
         'Require native435 Source packets')
    paths = lp + dp + [ROOT / 'SOURCE_MANIFEST.json', ROOT / 'dependency-lock.json',
                       ROOT / 'lean-toolchain', ROOT / 'lakefile.lean', ROOT / 'lake-manifest.json',
                       Path(args.project_headers).resolve(strict=True)]
    manifest = read(ROOT / 'SOURCE_MANIFEST.json')
    need(manifest['Lean_version'] == '4.35.0', 'Source inventory must explicitly select native435')
    rows, order = manifest['source_records'], manifest['topological_order']
    need(len(rows) == len(order) == len(set(order)) == 772 and {r['module'] for r in rows} == set(order),
         'Source manifest must cover exact772 unique modules')
    records = {r['module']: r for r in rows}
    need(set(records).isdisjoint(LEAN_NAMES), 'PROJECT module collides with an audit-helper module')
    prior = set()
    for mod in order:
        row = records[mod]
        src = inside(ROOT / row['relative_source'], ROOT / 'src')
        need(src.stat().st_size == row['bytes'] and sha(src) == row['sha256'], 'Current mathematical Source changed')
        need(set(row['project_imports']) <= prior, 'Source order is not topological')
        need(set(row['project_imports']) <= set(order), 'Unknown PROJECT parent')
        prior.add(mod)
        paths.append(src)
    need({str(p.relative_to(ROOT)) for p in (ROOT / 'src').rglob('*.lean')} ==
         {r['relative_source'] for r in rows}, 'Unindexed/omitted PROJECT Source')
    headers = read(args.project_headers)
    need(len(headers) == 772 and [r['module'] for r in headers] == order, 'Headers must cover all772 in Source order')
    for h in headers:
        cmds = records[h['module']]['header_commands']
        actual = [i for i in h['imports'] if i['module'] != 'Init']
        wanted = [{'module': x['module'], 'importAll': x['all'], 'isMeta': x['meta'],
                   'isExported': x['public'] if h['isModule'] else True} for x in cmds]
        need(actual == wanted, 'Frozen header flags differ from current Source manifest')
    lock = read(ROOT / 'dependency-lock.json')
    need(lock['lean']['version'] == '4.35.0' and
         (ROOT / 'lean-toolchain').read_text(encoding='utf-8').strip() == 'leanprover/lean4:v4.35.0',
         'Not a coherent official native435 toolchain')
    return manifest, records, paths


def build_tools(output, runtime, project, public_roots, minimum_memory):
    obj, cdir, bindir = output / 'tools/objects', output / 'tools/c', output / 'tools/bin'
    for p in (obj, cdir, bindir):
        p.mkdir(parents=True)
    roots = [obj, project, *public_roots, runtime / 'lib/lean']
    env = {k: v for k, v in os.environ.items() if not k.startswith('LEAN_') and k not in
           ('AUDIT435_FROZEN_SCOPE_CONTRACT', 'DYLD_LIBRARY_PATH', 'LD_PRELOAD', 'LD_LIBRARY_PATH',
            'CFLAGS', 'CXXFLAGS', 'LDFLAGS', 'CPATH', 'LIBRARY_PATH')}
    env['LEAN_PATH'] = os.pathsep.join(str(p) for p in roots)
    env['LD_LIBRARY_PATH'] = str(runtime / 'lib/lean')
    env['PATH'] = str(runtime / 'bin') + os.pathsep + env.get('PATH', '')
    helpers = [n for n in LEAN_NAMES if n not in MAINS]
    waits = []
    for name in helpers + MAINS:
        argv = [str(runtime / 'bin/lean'), '-j1', '--trust=0', '-M4096', '--root=' + str(AUDIT),
                '-o', str(obj / (name + '.olean')), '-c', str(cdir / (name + '.c')), str(AUDIT / (name + '.lean'))]
        waits.append(run_child('emit_' + name, argv, output / 'tool_jobs' / ('emit_' + name), env, minimum_memory))
        waits.append(run_child('cc_' + name, [str(runtime / 'bin/leanc'), '-O2', '-c', '-o',
            str(obj / (name + '.o')), str(cdir / (name + '.c'))], output / 'tool_jobs' / ('cc_' + name), env, minimum_memory))
    for name in MAINS:
        argv = [str(runtime / 'bin/leanc'), '-O2', '-o', str(bindir / name)] + [str(obj / (n + '.o')) for n in helpers + [name]]
        waits.append(run_child('link_' + name, argv, output / 'tool_jobs' / ('link_' + name), env, minimum_memory))
    save(output / 'AUDIT_TOOL_BUILD_RESULT.json', {'schema': 'NATIVE435_FRESH_AUDIT_TOOL_BUILD_V1',
         'all_actual_steps_zero': True, 'actual_waits': waits,
         'runtime': str(runtime), 'lookup_roots': [str(p) for p in roots], 'Lean_Source_root': str(AUDIT),
         'artifacts': pins(p for root in (obj, cdir, bindir) for p in root.iterdir())})
    return bindir, env, roots


def module_text(encoded):
    key = typed_key(encoded)
    del key
    chunks, node = [], encoded
    while node != ['anonymous']:
        need(node[0] == 'str' and node[2] and '.' not in node[2], 'Module is not a string-component Name')
        chunks.append(node[2]); node = node[1]
    need(chunks, 'Anonymous owner module')
    return '.'.join(reversed(chunks))


def discovery_view(value, modules):
    need(value['schema'] == 'NATIVE435_INVENTORY_DISCOVERY_V1' and value['Lean_version'] == '4.35.0'
         and value['trust_level'] == 0 and value['module_order'] == modules
         and value['module_count'] == len(modules) and value['frozen_for_acceptance'] is False
         and value['mathematical_acceptance_claimed'] is False
         and value['all_complete_RAW_CI_equal_actual_kernel'] is True
         and value['new_kernel_replay_or_Std3_or_imported_body_PASS_claimed'] is False,
         'Wrong discovery/native trust/scope')
    raw, owned = names(value['typed_raw_names']), names(value['typed_owned_names'])
    need(owned <= raw and len(raw) == value['raw_unique'] and len(owned) == value['actual_context_owned'], 'Discovery partition differs')
    seen, display, inverse, by_module = set(), {}, {}, {m: [] for m in modules}
    rows = value['typed_occurrence_catalog']
    for row in rows:
        key = typed_key(row['typed_name']); mod = row['module']
        need(mod in by_module and row['duplicate'] is (key in seen), 'Discovery occurrence/duplicate differs')
        need(key not in display or display[key] == row['name'], 'Typed/display mismatch')
        need(row['name'] not in inverse or inverse[row['name']] == key, 'Display is not structurally injective')
        need(type(row['index']) is int and row['index'] == len(by_module[mod]), 'Incomplete module occurrence index')
        seen.add(key); display[key] = row['name']; inverse[row['name']] = key
        by_module[mod].append(key)
    need(seen == raw and len(rows) == value['raw_occurrences'] == len(raw) + value['exact_duplicates']
         and sum(r['duplicate'] for r in rows) == value['exact_duplicates'], 'Complete discovery RAW conservation failed')
    owners = {}
    for row in value['typed_raw_owner_pairs']:
        key = typed_key(row['name'])
        need(key in raw and key not in owners, 'Discovery owner missing/repeated')
        owners[key] = module_text(row['owner'])
    need(set(owners) == raw and {k for k, owner in owners.items() if owner in modules} == owned,
         'Actual discovery loaded-owner partition differs')
    headers = value['module_headers']
    need([r['module'] for r in headers] == modules and
         {r['module'] for r in headers if r['complete_raw_count'] == 0} == set(value['zero_RAW_modules']),
         'Zero-RAW/module coverage differs')
    for row in headers:
        need(row['complete_raw_count'] == len(by_module[row['module']]), 'Module complete RAW table omitted')
    return {'raw': raw, 'owned': owned, 'owners': owners, 'display': display,
            'inverse': inverse, 'by_module': by_module, 'catalog': rows}


def verify_child_reference(item):
    path, value = verified_reference(item, 'closed native audit/discovery wait')
    need(value['actual_exit'] == 0 and value['natural_wait'] is True and value['natural_completion'] is True
         and not value['resource_stop_sent'] and value['monitor_error'] is None, 'Discovery child did not pass naturally')
    spec = read(path.parent / 'JOB_SPEC.json'); identity = read(path.parent / 'LINUX_PID.json')
    need(spec['argv'] == identity['argv'] == value['argv'] and identity['pid'] == value['pid']
         and identity['start_ticks'] == value['start_ticks'], 'Native wait identity/argv differs')
    files = [path, path.parent / 'JOB_SPEC.json', path.parent / 'LINUX_PID.json']
    for stream in ('stdout', 'stderr'):
        p = path.parent / stream
        need(sha(p) == value[stream + '_sha256'], 'Actual native stream changed'); files.append(p)
    return value, files


def complete_manifest(project_discovery, roots):
    modules, ordinary, parts, files = [], {}, {}, []
    expected = project_discovery['imported_modules']
    rows = project_discovery['imported_module_parts']
    need(len(expected) == len(set(expected)) == len(rows) and [r['module'] for r in rows] == expected,
         'Incomplete actual imported-module enumeration')
    allowed = [str(p.resolve()) for p in roots]
    for row in rows:
        mod, base, paths = row['module'], row['ordinary'], row['parts']
        need(len(paths) in (1, 3) and len(paths) == len(set(paths)) and
             paths == [base] + ([base + '.server', base + '.private'] if len(paths) == 3 else []),
             'Not the complete ordered official serialized prefix')
        resolved = [str(Path(p).resolve(strict=True)) for p in paths]
        need(paths == resolved and all(any(str(p).startswith(root + os.sep) for root in allowed) for p in paths),
             'Unqualified/aliased complete serialized part')
        need(all(Path(p).is_file() for p in paths), 'Missing complete part')
        modules.append({'module': mod, 'ordinary': base, 'parts': paths, 'parts_sha256': [sha(p) for p in paths]})
        ordinary[mod], parts[mod] = base, paths; files.extend(paths)
    W = {'schema': 'FRESH_GLOBAL_COMPLETE_LITERAL_W_MANIFEST_V1', 'modules': modules,
         'module_count': len(modules), 'part_count': len(files), 'allowed_roots': allowed}
    W['manifest_identity'] = hashlib.sha256(json.dumps(W, sort_keys=True, separators=(',', ':')).encode()).hexdigest()
    return W, ordinary, parts, files


def derive_batches(discovery, records, max_modules):
    """Merge shared serialized names, then quotient-DAG SCCs; keep every zero-RAW module."""
    order = discovery['module_order']; rank = {m: i for i, m in enumerate(order)}
    parent = {m: m for m in order}
    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]; x = parent[x]
        return x
    def merge(a, b):
        a, b = find(a), find(b)
        if a != b:
            parent[max((a, b), key=rank.get)] = min((a, b), key=rank.get)
    first = {}
    for row in discovery['typed_occurrence_catalog']:
        key = typed_key(row['typed_name']); mod = row['module']
        if key in first:
            merge(mod, first[key])
        else:
            first[key] = mod
    graph = {}
    for m in order:
        r = find(m); graph.setdefault(r, set())
        graph[r].update(find(p) for p in records[m]['project_imports'] if find(p) != r)
    counter, stack, indices, low, active = [0], [], {}, {}, set()
    def visit(v):
        indices[v] = low[v] = counter[0]; counter[0] += 1; stack.append(v); active.add(v)
        for w in graph[v]:
            if w not in indices:
                visit(w); low[v] = min(low[v], low[w])
            elif w in active:
                low[v] = min(low[v], indices[w])
        if low[v] == indices[v]:
            group = []
            while True:
                w = stack.pop(); active.remove(w); group.append(w)
                if w == v:
                    break
            for w in group[1:]:
                merge(group[0], w)
    for v in sorted(graph, key=rank.get):
        if v not in indices:
            visit(v)
    groups, deps = {}, {}
    for m in order:
        r = find(m); groups.setdefault(r, []).append(m); deps.setdefault(r, set())
        deps[r].update(find(p) for p in records[m]['project_imports'] if find(p) != r)
    sequence, accepted = [], set()
    while len(accepted) < len(groups):
        ready = [r for r in groups if r not in accepted and deps[r] <= accepted]
        need(ready, 'Duplicate-convex quotient still has a dependency cycle')
        r = min(ready, key=lambda x: min(rank[m] for m in groups[x]))
        sequence.append(groups[r]); accepted.add(r)
    module_keys = {m: set() for m in order}
    for row in discovery['typed_occurrence_catalog']:
        module_keys[row['module']].add(typed_key(row['typed_name']))
    batches, current = [], []
    for group in sequence:
        if current and len(current) + len(group) > max_modules and any(module_keys[m] for m in current):
            batches.append(current); current = []
        current.extend(group)
    if current:
        if any(module_keys[m] for m in current):
            batches.append(current)
        else:
            need(batches, 'PROJECT has no RAW declarations'); batches[-1].extend(current)
    checked, seen, result = set(), set(), []
    for i, modules in enumerate(batches, 1):
        selected = set(modules); modules = [m for m in order if m in selected]
        need(selected.isdisjoint(checked) and all(set(records[m]['project_imports']) <= checked | selected for m in selected),
             'Batch ancestry is not certified before use')
        rows = [r for r in discovery['typed_occurrence_catalog'] if r['module'] in selected]
        raw = {typed_key(r['typed_name']) for r in rows}
        need(raw and not (raw & seen), 'Cross-batch RAW duplicate/empty replay scope')
        result.append({'id': 'project_batch_%03d' % i, 'module_order': modules,
                       'raw_unique': len(raw), 'raw_occurrences': len(rows),
                       'duplicate_occurrences': len(rows) - len(raw)})
        seen |= raw; checked |= selected
    need(checked == set(order) and seen == names(discovery['typed_raw_names']) and
         sum(b['raw_occurrences'] for b in result) == discovery['raw_occurrences'] and
         sum(b['duplicate_occurrences'] for b in result) == discovery['exact_duplicates'],
         'Derived complete batch conservation failed')
    return result


def qualify_tools(discovery_output):
    path = discovery_output / 'AUDIT_TOOL_BUILD_RESULT.json'; build = read(path)
    need(build['schema'] == 'NATIVE435_FRESH_AUDIT_TOOL_BUILD_V1' and build['all_actual_steps_zero'] is True
         and len(build['actual_waits']) == 2 * len(LEAN_NAMES) + len(MAINS), 'Incomplete actual audit-tool build')
    inputs = [path]
    runtime = Path(build['runtime']); obj = discovery_output / 'tools/objects'; cdir = discovery_output / 'tools/c'
    bindir = discovery_output / 'tools/bin'; helpers = [n for n in LEAN_NAMES if n not in MAINS]
    need(Path(build['Lean_Source_root']) == AUDIT and Path(build['lookup_roots'][0]) == obj,
         'Actual audit compiler Source/lookup root differs')
    commands = []
    for name in helpers + MAINS:
        commands.append([str(runtime / 'bin/lean'), '-j1', '--trust=0', '-M4096', '--root=' + str(AUDIT),
            '-o', str(obj / (name + '.olean')), '-c', str(cdir / (name + '.c')), str(AUDIT / (name + '.lean'))])
        commands.append([str(runtime / 'bin/leanc'), '-O2', '-c', '-o', str(obj / (name + '.o')), str(cdir / (name + '.c'))])
    for name in MAINS:
        commands.append([str(runtime / 'bin/leanc'), '-O2', '-o', str(bindir / name)] + [str(obj / (n + '.o')) for n in helpers + [name]])
    for item, command in zip(build['actual_waits'], commands):
        wait, files = verify_child_reference(item); inputs.extend(files)
        spec = read(Path(item['path']).parent / 'JOB_SPEC.json')
        need(wait['argv'] == command and spec['LEAN_PATH'] == os.pathsep.join(build['lookup_roots'])
             and spec['cwd'] == str(ROOT), 'Actual trust-zero compile/link or lookup argv differs')
    need(not unchanged(build['artifacts']), 'Compiled audit tools changed')
    inputs.extend(Path(p) for p in build['artifacts'])
    return inputs


def discovery_stage(args, manifest_source, records, source_paths, project, runtime, public_roots, inherited, build_inputs):
    global CLAIMED_OUTPUT
    out = local_path(args.output).resolve(); need(not out.exists(), 'Discovery output must be fresh'); out.mkdir(parents=True)
    CLAIMED_OUTPUT = out
    before_sources = pins(source_paths)
    binaries, env, roots = build_tools(out, runtime, project, public_roots, args.minimum_memory_gib * GIB)
    need(not unchanged(before_sources), 'Source changed while compiling discovery/audit tools')
    initial = pins(source_paths + build_inputs + [Path(p) for p in inherited] + qualify_tools(out))
    need(all(initial.get(p) == h for p, h in inherited.items()), 'Fresh build input bytes changed')
    epoch = namespace(roots)
    save(out / 'BEFORE_INPUT_GUARDS.json', {'all_exact': True, 'files': initial, 'namespace': epoch})
    result_file = out / 'PROJECT_INVENTORY_DISCOVERY.json'
    argv = [str(binaries / 'Native435Discover'), 'project', str(ROOT / 'SOURCE_MANIFEST.json'), 'unused', str(project), str(result_file)]
    wait = run_child('complete772_inventory_discovery', argv, out / 'job_project', env, args.minimum_memory_gib * GIB)
    need('NATIVE435_INVENTORY_DISCOVERY_COMPLETE_NOT_ACCEPTANCE' in
         (out / 'job_project/stdout').read_text(encoding='utf-8'), 'Discovery completion marker missing')
    actual = read(result_file); current = discovery_view(actual, manifest_source['topological_order'])
    headers = read(args.project_headers)
    for row, wanted in zip(actual['module_headers'], headers):
        need(row['module'] == wanted['module'] and row['imports'] == wanted['imports'] and
             row['isModule'] == wanted['isModule'], 'Fresh serialized complete header differs from Source header')
    W, bases, parts, object_files = complete_manifest(actual, roots)
    need(set(actual['module_order']) <= set(bases), 'PROJECT missing from actual imported scope')
    for mod in actual['module_order']:
        need(Path(bases[mod]) == project / (mod.replace('.', '/') + '.olean'), 'PROJECT lookup root changed')
    save(out / 'canonical-W.json', W)
    save(out / 'qualified-probe.json', {'ordinary_paths': bases, 'module_parts': parts,
         'allowed_roots': W['allowed_roots'], 'actual_probe_wait': wait})
    save(out / 'project-index.json', {'source_records': manifest_source['source_records'], 'topological_order': actual['module_order']})
    # The full import scope is already guarded by the genuine producer; this joins every actual W part.
    need(all(str(Path(p).resolve()) in initial and initial[str(Path(p).resolve())] == sha(p) for p in object_files),
         'Producer/tool guards omitted an actual complete serialized input')
    owner_modules = sorted({current['owners'][k] for k in current['raw'] - current['owned']})
    owners = []
    for i, mod in enumerate(owner_modules, 1):
        need(mod not in records and mod in bases, 'Borrowed root actual owner is unqualified')
        root = next((p for p in public_roots if str(p / (mod.replace('.', '/') + '.olean')) == bases[mod]), None)
        need(root is not None, 'Borrowed owner is not in qualified PUBLIC tree')
        path = out / ('OWNER_%03d_INVENTORY_DISCOVERY.json' % i)
        argv = [str(binaries / 'Native435Discover'), 'owner', str(ROOT / 'SOURCE_MANIFEST.json'), mod, str(root), str(path)]
        ow = run_child('owner_%03d_inventory_discovery' % i, argv, out / ('job_owner_%03d' % i), env, args.minimum_memory_gib * GIB)
        need('NATIVE435_INVENTORY_DISCOVERY_COMPLETE_NOT_ACCEPTANCE' in
             (out / ('job_owner_%03d' % i) / 'stdout').read_text(encoding='utf-8'), 'Owner discovery completion marker missing')
        value = read(path); ov = discovery_view(value, [mod])
        need(ov['owned'] == ov['raw'] and value['exact_duplicates'] == 0,
             'Actual owner has a recursive/masked RAW boundary: requires an explicit new port, never silently drop it')
        need(set(value['imported_modules']) <= set(actual['imported_modules']), 'Owner imports outside full772 W scope')
        for row in value['imported_module_parts']:
            need(row['ordinary'] == bases[row['module']] and row['parts'] == parts[row['module']], 'Owner actual complete route differs')
        borrowed_here = {k for k in current['raw'] - current['owned'] if current['owners'][k] == mod}
        need(borrowed_here <= ov['owned'], 'Actual PUBLIC owner full RAW omitted a borrowed PROJECT root')
        owners.append({'id': 'owner_%03d' % i, 'module': mod, 'raw_unique': value['raw_unique'],
                       'discovery_result': ref(path), 'actual_wait': ow})
    changed, same = unchanged(initial), namespace(roots) == epoch
    save(out / 'AFTER_INPUT_GUARDS.json', {'all_unchanged': not changed and same, 'changed': changed,
         'namespace_unchanged': same, 'files': initial})
    need(not changed and same, 'Discovery input content/lookup changed')
    save(out / 'DISCOVERY_RESULT.json', {'schema': 'NATIVE435_CLOSED_SCOPE_DISCOVERY_RESULT_V1',
         'Lean_version': '4.35.0', 'complete_discovery_pass': True, 'acceptance_claimed': False,
         'PROJECT': ref(result_file), 'PROJECT_actual_wait': wait, 'public_owners': owners,
         'fresh_build': ref(args.build_result), 'source_manifest': ref(ROOT / 'SOURCE_MANIFEST.json'),
         'dependency_manifest_origin': dependency_manifest_origin(args),
         'dependency_lock': ref(ROOT / 'dependency-lock.json'), 'runtime_lean': ref(runtime / 'bin/lean'),
         'Lean_Source_packet': ref(args.lean_source_packet), 'driver_Source_packet': ref(args.driver_source_packet),
         'tool_build': ref(out / 'AUDIT_TOOL_BUILD_RESULT.json'), 'canonical_W': ref(out / 'canonical-W.json'),
         'qualified_probe': ref(out / 'qualified-probe.json'), 'project_index': ref(out / 'project-index.json'),
         'project_headers': ref(args.project_headers), 'lookup_roots': [str(p) for p in roots],
         'before': ref(out / 'BEFORE_INPUT_GUARDS.json'), 'after': ref(out / 'AFTER_INPUT_GUARDS.json')})


def qualify_discovery(args, manifest_source):
    path = local_path(args.discovery_result).resolve(strict=True)
    need(sha(path) == args.reviewed_discovery_result_sha256, 'Select independently reviewed actual discovery bytes')
    result = read(path)
    need(result['schema'] == 'NATIVE435_CLOSED_SCOPE_DISCOVERY_RESULT_V1' and result['Lean_version'] == '4.35.0'
         and result['complete_discovery_pass'] is True and result['acceptance_claimed'] is False, 'Discovery is not an acceptance certificate')
    inputs = [path]
    values = {}
    for field in ['PROJECT', 'fresh_build', 'source_manifest', 'dependency_lock', 'runtime_lean', 'Lean_Source_packet',
                  'driver_Source_packet', 'tool_build', 'canonical_W', 'qualified_probe', 'project_index', 'project_headers', 'before', 'after']:
        p, value = verified_reference(result[field], 'discovery ' + field, field != 'runtime_lean')
        inputs.append(p); values[field] = value
    need(result['source_manifest']['sha256'] == sha(ROOT / 'SOURCE_MANIFEST.json') and
         result['dependency_lock']['sha256'] == sha(ROOT / 'dependency-lock.json') and
         result['Lean_Source_packet']['sha256'] == args.reviewed_lean_source_packet_sha256 and
         result['driver_Source_packet']['sha256'] == args.reviewed_driver_source_packet_sha256 and
         result['project_headers']['sha256'] == sha(args.project_headers) and
         local_path(result['fresh_build']['path']).resolve() == local_path(args.build_result).resolve(), 'Discovery selected another coherent build/Source')
    wait, files = verify_child_reference(result['PROJECT_actual_wait']); inputs.extend(files)
    current = discovery_view(values['PROJECT'], manifest_source['topological_order'])
    need(wait['argv'][1:] == ['project', str(ROOT / 'SOURCE_MANIFEST.json'), 'unused',
         values['PROJECT']['actual_root'], result['PROJECT']['path']], 'Actual complete discovery argv differs')
    need(values['before']['all_exact'] is True and values['after']['all_unchanged'] is True and
         values['after']['changed'] == [] and values['after']['namespace_unchanged'] is True and
         values['before']['files'] == values['after']['files'] and not unchanged(values['before']['files']), 'Discovery complete guards no longer qualify')
    inputs.extend(Path(p) for p in values['before']['files']); inputs.extend(qualify_tools(path.parent))
    roots = [local_path(p).resolve() for p in result['lookup_roots']]
    need(values['tool_build']['lookup_roots'] == result['lookup_roots'] and
         Path(values['tool_build']['runtime']) == Path(args.runtime).resolve(strict=True) and
         result['runtime_lean']['sha256'] == sha(Path(args.runtime) / 'bin/lean'), 'Tool runtime/lookup differs from selected native435 runtime')
    need(namespace(roots) == values['before']['namespace'], 'Discovery frozen lookup namespace changed')
    W, bases, parts, objects = complete_manifest(values['PROJECT'], roots)
    need(W == values['canonical_W'] and values['qualified_probe']['ordinary_paths'] == bases and
         values['qualified_probe']['module_parts'] == parts, 'Discovery W/probe not actually derived')
    inputs.extend(objects)
    selected_owners, owner_values = [], {}
    actual_modules = sorted({current['owners'][k] for k in current['raw'] - current['owned']})
    need([r['module'] for r in result['public_owners']] == actual_modules, 'Discovery PUBLIC owner inventory truncated')
    for i, row in enumerate(result['public_owners'], 1):
        p, owner = verified_reference(row['discovery_result'], 'actual owner discovery'); inputs.append(p)
        ow, files = verify_child_reference(row['actual_wait']); inputs.extend(files)
        ov = discovery_view(owner, [row['module']])
        need(row['id'] == 'owner_%03d' % i and row['raw_unique'] == len(ov['raw']) and ov['owned'] == ov['raw']
             and owner['exact_duplicates'] == 0 and set(owner['imported_modules']) <= set(bases), 'Owner inventory requires explicit recursive qualification')
        need(ow['argv'][1:] == ['owner', str(ROOT / 'SOURCE_MANIFEST.json'), row['module'], owner['actual_root'], str(p)], 'Actual owner discovery argv differs')
        for part in owner['imported_module_parts']:
            need(part['ordinary'] == bases[part['module']] and part['parts'] == parts[part['module']], 'Owner complete lookup route changed')
        need({k for k in current['raw'] - current['owned'] if current['owners'][k] == row['module']} <= ov['owned'], 'Borrowed root missing from prescribed actual owner RAW')
        selected_owners.append({'id': row['id'], 'module': row['module'], 'raw_unique': row['raw_unique']})
        owner_values[row['id']] = owner
    return result, values, current, selected_owners, owner_values, inputs


def derive_contract(args, manifest_source, records):
    result, values, current, owners, _, inputs = qualify_discovery(args, manifest_source)
    actual = values['PROJECT']; borrowed = current['raw'] - current['owned']
    typed = {typed_key(n): n for n in actual['typed_raw_names']}
    for key in borrowed:
        # The unchanged Lean selected-owner CFG API parses display names by Name.str/splitOn.
        # Structural injectivity alone does not prove that this particular API round-trips.
        rebuilt = ['anonymous']
        for component in current['display'][key].split('.'):
            need(component, 'Selected borrowed name has an empty display component')
            rebuilt = ['str', rebuilt, component]
        need(typed_key(rebuilt) == key,
             'Selected borrowed structural Name cannot round-trip through the reviewed string-only CFG API')
    contract = {'schema': 'NATIVE435_FROZEN_STRONG_SCOPE_CONTRACT_V1', 'Lean_version': '4.35.0',
        'frozen_for_acceptance': True, 'new_proof_acceptance_claimed': False,
        'source_manifest_sha256': sha(ROOT / 'SOURCE_MANIFEST.json'), 'dependency_lock_sha256': sha(ROOT / 'dependency-lock.json'),
        'runtime_lean_sha256': result['runtime_lean']['sha256'], 'discovery_result_sha256': sha(args.discovery_result),
        'discovery_actual_wait_sha256': result['PROJECT_actual_wait']['sha256'],
        'project_headers_sha256': sha(args.project_headers), 'project_modules': actual['module_order'],
        'imported_modules': actual['imported_modules'], 'expected': {'project_modules': 772,
            'imported_modules': len(actual['imported_modules']), 'complete_parts': values['canonical_W']['part_count'],
            'raw_unique': actual['raw_unique'], 'raw_occurrences': actual['raw_occurrences'],
            'exact_duplicates': actual['exact_duplicates'], 'canonical_PROJECT_roots': len(current['owned']),
            'canonical_borrowed_roots': len(borrowed)}, 'public_owners': owners,
        'selected_borrowed_roots': [{'typed_name': typed[k], 'name': current['display'][k], 'actual_owner': current['owners'][k]} for k in sorted(borrowed)],
        'project_batches': derive_batches(actual, records, args.max_batch_modules),
        'batch_derivation': {'maximum_requested_modules': args.max_batch_modules,
             'all_shared_RAW_modules_unioned': True, 'dependency_SCCs_merged': True,
             'all_zero_RAW_modules_preserved': True},
        'project_source_sha256': {m: r['sha256'] for m, r in records.items()},
        'actual_discovery': ref(args.discovery_result), 'discovery_guarded_inputs': pins(inputs)}
    return contract


def dependency_manifest_origin(args):
    """A genuine historical dependency manifest reference is not a new current-file pin."""
    build = read(args.build_result)
    dependency = read(build['dependency_build']['path'])
    return {'actual_dependency_result': build['dependency_build'],
            'actual_dependency_phase_Source_manifest': dependency['Source_manifest'],
            'current_PROJECT_Source_manifest': ref(ROOT / 'SOURCE_MANIFEST.json'),
            'same_manifest_bytes': dependency['Source_manifest']['sha256'] == sha(ROOT / 'SOURCE_MANIFEST.json'),
            'exact_current_external_targets_and_unchanged_lock_runtime_PUBLIC_qualified': True,
            'historical_manifest_reference_relabelled_as_current': False}


def acceptance_stage(args, manifest_source, records, source_paths, project, runtime, public_roots, inherited, build_inputs):
    global CLAIMED_OUTPUT
    scope_path = local_path(args.frozen_scope_contract).resolve(strict=True)
    need(sha(scope_path) == args.reviewed_frozen_scope_contract_sha256, 'Wrong independently frozen native435 scope')
    contract = read(scope_path)
    args.max_batch_modules = contract['batch_derivation']['maximum_requested_modules']
    need(derive_contract(args, manifest_source, records) == contract,
         'Frozen native435 scope is not the exact rederived complete discovery contract')
    result, values, current, _, _, discovery_inputs = qualify_discovery(args, manifest_source)
    discovery_output = local_path(args.discovery_result).resolve().parent
    binaries = discovery_output / 'tools/bin'
    roots = [local_path(p).resolve() for p in result['lookup_roots']]
    need(roots == [discovery_output / 'tools/objects', project, *public_roots, runtime / 'lib/lean'],
         'Acceptance actual ordered lookup roots differ from genuine discovery/build')
    env = {k: v for k, v in os.environ.items() if not k.startswith('LEAN_') and k not in
           ('AUDIT435_FROZEN_SCOPE_CONTRACT', 'DYLD_LIBRARY_PATH', 'LD_PRELOAD', 'LD_LIBRARY_PATH',
            'CFLAGS', 'CXXFLAGS', 'LDFLAGS', 'CPATH', 'LIBRARY_PATH')}
    env.update({'LEAN_PATH': os.pathsep.join(str(p) for p in roots),
                'LD_LIBRARY_PATH': str(runtime / 'lib/lean'),
                'PATH': str(runtime / 'bin') + os.pathsep + env.get('PATH', ''),
                'AUDIT435_FROZEN_SCOPE_CONTRACT': str(scope_path)})
    out = local_path(args.output).resolve(); need(not out.exists(), 'Acceptance output must be fresh'); out.mkdir(parents=True)
    CLAIMED_OUTPUT = out
    W = values['canonical_W']; probe = values['qualified_probe']
    index = values['project_index']
    save(out / 'canonical-W.json', W); save(out / 'qualified-probe.json', probe); save(out / 'project-index.json', index)
    initial = pins(source_paths + build_inputs + discovery_inputs + [scope_path] +
                   [Path(p) for p in inherited] + [out / 'canonical-W.json', out / 'qualified-probe.json', out / 'project-index.json'])
    need(all(initial.get(p) == h for p, h in inherited.items()), 'Coherent native435 build input changed before acceptance')
    epoch = namespace(roots)
    save(out / 'BEFORE_INPUT_GUARDS.json', {'all_exact': True, 'files': initial, 'namespace': epoch,
         'frozen_scope_contract': ref(scope_path), 'actual_discovery': ref(args.discovery_result)})
    acceptance_components(args, out, runtime, public_roots, project, binaries, env, roots,
        out / 'project-index.json', W, probe['ordinary_paths'], contract, records, initial, epoch,
        local_path(args.build_result).resolve(), values['PROJECT'])


def verified_phase(item, argv, permitted=(0,)):
    wait_path, wait = verified_reference(item['wait'], 'genuine native435 phase wait')
    identity_path, identity = verified_reference(item['identity'], 'genuine native435 phase identity')
    need(wait['schema'] == 'MIGRATE435_NATIVE_ACTUAL_WAIT_V4' and wait == item['actual'] and
         wait['actual_exit'] in permitted and wait['runner_exit'] == wait['actual_exit'] and
         wait['natural_wait'] is True and wait['natural_completion'] is (wait['actual_exit'] == 0) and
         not wait['resource_stop_requested'] and not wait['resource_stop_sent'] and
         wait['monitor_error'] is None and wait['stop_error'] is None,
         'Actual native435 phase was not a closed natural selected completion')
    need(identity['pid'] == wait['actual_pid'] and str(identity['start_ticks']) == str(wait['start_ticks'])
         and identity['argv'] == argv and not wait['final_owned_snapshot']['owned_members']
         and not wait['final_owned_snapshot']['escaped_session_or_group_members'], 'Actual native phase identity/ownership/argv differs')
    paths = [wait_path, identity_path]
    for stream in ('stdout', 'stderr'):
        path, _ = verified_reference(item[stream], 'native ' + stream, False)
        need(path == wait_path.parent / stream and sha(path) == wait[stream + '_sha256'], 'Native closed stream differs')
        paths.append(path)
    return wait, paths


def compare_build_guards(build, inputs):
    bp, before = verified_reference(build['before'], 'native435 build BEFORE'); inputs.append(bp)
    ap, after = verified_reference(build['after'], 'native435 build AFTER'); inputs.append(ap)
    need(before['schema'] == after['schema'] == 'PUBLIC772_NATIVE435_BUILD_COMPLETE_INPUT_GUARDS_V2'
         and before['immutable'] == after['immutable'] and before['authority'] == after['authority']
         and after['all_inputs_unchanged'] is True and after['changed_prior_inputs'] == [],
         'Complete native435 build immutable input guard differs')
    for name, old in before['existing_dependency_outputs'].items():
        new = after['existing_dependency_outputs'][name]
        need(all(new['files'].get(p) == h and new['routes'].get(p) == old['routes'][p] for p, h in old['files'].items())
             and all(new['namespace'].get(p) == v for p, v in old['namespace'].items()), 'Preexisting PUBLIC input changed')
    for value in (before, after):
        flat, routes = {}, {}
        for group in ('immutable', 'existing_dependency_outputs'):
            for row in value[group].values():
                for p, h in row['files'].items():
                    need(p not in flat or flat[p] == h, 'Conflicting guard input alias'); flat[p] = h
                routes.update(row['routes'])
        flat.update(value['authority'])
        need(flat == value['files'] and routes == value['routes'] and
             value['execution']['Source'] == build['producer_Source'] and
             value['execution']['separate_native_guard_child_claimed'] is False,
             'Complete flat byte/route guard omitted a nested input')
    return before, after


def qualify_lake_producer(args, build, result_path, runtime, public_roots, source_by_module):
    """Admit new435 generation, explicit same435 partial lineage, and one final whole Lake0."""
    need(sha(result_path) == args.reviewed_build_result_sha256, 'Select independently observed actual435 build result bytes')
    need(build['schema'] == 'FRESH_PUBLIC772_LAKE_PROJECT_BUILD_RESULT_V2_LEAN435' and
         build['all772_fresh_Lake_build_pass'] is True and build['all772_current_Source_coherent_Lake_build_pass'] is True and
         build['expected_modules'] == 772 and build['input_guards_unchanged'] is True and build['validation_error'] is None and
         build['historical_PROJECT_objects_copied_or_reused'] is False and build['per_module_native_child_waits_claimed'] is False and
         build['frozen_lakefile_moreLeanArgs_trust0_verified'] is True and build['strict_whole_article_acceptance'] is False and
         build['no_cache_flag_requested'] is True and build['rehash_flag_requested'] is True,
         'Require genuine complete current-Source native435 Lake build, separate from strong acceptance')
    need(Path(build['repository_root']).resolve() == ROOT and Path(build['runtime_root']).resolve() == runtime,
         'Actual native435 repository/runtime differs')
    project = local_path(build['project_object_root']).resolve(strict=True)
    need(project == ROOT / '.lake/build/lib/lean', 'Wrong current PROJECT object root')
    inputs = [result_path]
    packet, packet_paths = packet_inputs(args.build_source_packet, args.reviewed_build_source_packet_sha256, 'native435 Lake producer')
    inputs.extend(packet_paths)
    need(build['producer_Source_packet'] == ref(args.build_source_packet), 'Actual producer packet selection differs')
    producer = Path(args.build_source_packet).resolve().parent / packet['selected_producer']
    need(build['producer_Source'] == ref(producer) and producer in packet_paths, 'Executed producer Source is not selected payload')
    for field, path in [('Source_manifest', ROOT / 'SOURCE_MANIFEST.json'), ('dependency_lock', ROOT / 'dependency-lock.json')]:
        need(build[field] == ref(path), 'Actual current ' + field + ' differs'); inputs.append(path)
    lock = read(ROOT / 'dependency-lock.json')
    need(lock['schema'] == 'PUBLIC_FRACTAL_DEPENDENCY_LOCK435_V1' and lock['patches'] == [] and
         len(lock['packages']) == len({p['name'] for p in lock['packages']}) == 9, 'Require unmodified official435 nine-package lock')
    need(sha(runtime / 'bin/lean') == lock['lean']['compiler_sha256']['linux'], 'Selected official435 compiler differs')
    package_paths = [(ROOT / lock['packages_directory'] / p['name']).resolve(strict=True) for p in lock['packages']]
    expected_public = [p / '.lake/build/lib/lean' for p in package_paths]
    actual_packages = [Path(p).resolve() for p in build['package_roots']]
    actual_public = [Path(p).resolve() for p in build['public_roots']]
    need(len(actual_packages) == len(set(actual_packages)) == 9 and set(actual_packages) == set(package_paths) and
         actual_public == [p / '.lake/build/lib/lean' for p in actual_packages] and set(actual_public) == set(expected_public),
         'Locked PUBLIC package membership/routes differ')
    lookup = [Path(p).resolve() for p in build['lookup_root_order']]
    need(len(lookup) == len(set(lookup)) and set(lookup) == {project, runtime / 'lib/lean', *expected_public}
         and public_roots == [p for p in lookup if p not in (project, runtime / 'lib/lean')], 'Actual ordered PUBLIC lookup differs')
    cp, config = verified_reference(build['configuration'], 'actual prepared whole Lake configuration'); inputs.append(cp)
    need(config['schema'] == 'PREPARED_NATIVE435_COMPLETE772_LAKE_BUILD_V1' and
         all(build[k] == v for k, v in config.items() if k != 'schema'), 'Build changed its prepared authority')
    spec = config['spec']; argv = spec['argv']
    collect = config.get('collect_independent_errors', False)
    need(type(collect) is bool, 'Error-collection selection must be a true boolean')
    tail = [str(runtime / 'bin/lake'), '--no-cache', '--rehash'] + ([] if collect else ['--fail-fast']) + ['build', 'FractalSaturation']
    need(argv[-len(tail):] == tail and argv[0] == '/usr/bin/env' and
         all(re.fullmatch('[A-Z_]+=[^\x00]*', x) for x in argv[1:-len(tail)]) and spec['cwd'] == str(ROOT), 'Not the exact official complete-library invocation')
    _, actual_files = verified_phase(build['actual_Lake_wait'], argv); inputs.extend(actual_files)
    # The complete configuration/argv comparison is closed; do not retain its duplicate object inventory.
    del config, spec
    for stream in ('stdout', 'stderr'):
        text = Path(build['actual_Lake_wait'][stream]['path']).read_text(encoding='utf-8', errors='strict')
        need("declaration uses 'sorry'" not in text and 'declaration uses `sorry`' not in text, 'Compiler admitted a proof')
    pp, probe = verified_reference(build['lookup_environment_probe'], 'actual official Lake metadata probe'); inputs.append(pp)
    code = "import os,json;print(json.dumps({k:os.environ.get(k)for k in ['LEAN_PATH','LEAN_SRC_PATH','LEAN_SYSROOT','LEAN_PLUGIN_PATH','PATH','LEAN_NUM_THREADS']}))"
    need(probe['schema'] == 'NATIVE435_ACTUAL_LAKE_ENVIRONMENT_PROBE_WAIT_V1' and probe['actual_exit'] == 0 and
         probe['actual_wait'] is True and probe['actual_pid'] != build['actual_Lake_wait']['actual']['actual_pid'] and
         probe['argv'] == [str(runtime / 'bin/lake'), 'env', '/usr/bin/python3', '-B', '-c', code], 'Probe was confused with compiler completion')
    for stream in ('stdout', 'stderr'):
        p, _ = verified_reference(probe[stream], 'actual environment ' + stream, False); inputs.append(p)
    actual_env = read(probe['stdout']['path'])
    need(actual_env == build['actual_Lake_environment'], 'Actual Lake environment differs')
    environment_roots = [(Path(p) if Path(p).is_absolute() else ROOT / p).resolve() for p in actual_env['LEAN_PATH'].split(os.pathsep) if p]
    if runtime / 'lib/lean' not in environment_roots:
        environment_roots.append(runtime / 'lib/lean')
    need(environment_roots == lookup, 'Recorded lookup order was not actually observed')
    before, after = compare_build_guards(build, inputs)
    executed_support = Path(args.build_source_packet).resolve().parent / 'prepare_dependency_build_v2.py'
    need(executed_support in packet_paths, 'Actual producer helper omitted by selected packet')
    producer_before_authority = [Path(args.build_source_packet).resolve(), producer, executed_support,
                                 ROOT / 'SOURCE_MANIFEST.json', ROOT / 'dependency-lock.json']
    need(all(before['files'].get(str(p)) == sha(p) for p in producer_before_authority),
         'Genuine build BEFORE omitted actually executed Source/helper/packet authority')
    # AFTER carries the independently checked immutable/current maps used below; BEFORE is no longer read.
    del before
    # Unused packet documentation/history is verified now and guarded by this new audit,
    # without inventing an earlier producer BEFORE pin for files that it did not use.
    # Preserve every current runtime/PUBLIC/Source byte admitted by the actual producer.
    inherited = {}
    for p, h in after['files'].items():
        canonical = str(Path(p).resolve(strict=True))
        need(canonical not in inherited or inherited[canonical] == h, 'Conflicting physical build input alias')
        inherited[canonical] = h
    need(not unchanged(inherited), 'Native435 whole-build input changed since closure')
    for p, route in after['routes'].items():
        need(str(Path(p).resolve(strict=True)) == route, 'Native435 qualified physical input route changed')
    dp, dependency = verified_reference(build['dependency_build'], 'genuine new435 dependency closure'); inputs.append(dp)
    need(dependency['schema'] == 'NATIVE435_REQUIRED_DEPENDENCY_CLOSURE_BUILD_RESULT_V1' and
         dependency['needed_dependency_closure_build_pass'] is True and dependency['input_guards_unchanged'] is True and
         dependency['validation_error'] is None and
         Path(dependency['repository']).resolve() == ROOT and Path(dependency['runtime_root']).resolve() == runtime,
         'Dependency closure belongs to another Source/runtime or did not pass')
    dconfig = read(dp.parent / 'CONFIG.json'); inputs.append(dp.parent / 'CONFIG.json')
    historical_manifest = dependency['Source_manifest']
    need(dconfig['Source_manifest'] == historical_manifest and
         Path(historical_manifest['path']).resolve() == ROOT / 'SOURCE_MANIFEST.json' and
         re.fullmatch('[0-9a-f]{64}', historical_manifest['sha256']) and
         type(historical_manifest['bytes']) is int and historical_manifest['bytes'] > 0,
         'Preserve the genuine dependency-phase manifest identity; never relabel it as the current Source')
    need(dconfig['Source'] == dependency['Source'] == ref(executed_support), 'Actual dependency producer Source differs')
    _, files = verified_phase(dependency['actual_Lake_wait'], dconfig['spec']['argv']); inputs.extend(files)
    targets = sorted({m for r in source_by_module.values() for m in r['external_imports']
                      if not (runtime / 'lib/lean' / (m.replace('.', '/') + '.olean')).is_file()})
    need(dependency['external_targets'] == targets and dependency['external_target_count'] == len(targets)
         and dconfig['external_targets'] == targets and len(dependency['dependency_outputs']) == len(targets)
         and {r['module'] for r in dependency['dependency_outputs']} == set(targets), 'Dependency boundary was truncated or copied from old counts')
    dep_before_path, dep_before = verified_reference(dependency['before'], 'genuine dependency BEFORE'); inputs.append(dep_before_path)
    dep_after_path, dep_after = verified_reference(dependency['after'], 'genuine dependency AFTER'); inputs.append(dep_after_path)
    need(dep_before['immutable'] == dep_after['immutable'] and dep_before['authority'] == dep_after['authority']
         and dep_after['all_inputs_unchanged'] is True and dep_after['changed_existing_dependency_outputs'] == [],
         'Dependency phase immutable inputs were not unchanged at their actual completion')
    need(dep_before['immutable']['repository']['files'][str(ROOT / 'SOURCE_MANIFEST.json')] == historical_manifest['sha256'] and
         dep_before['immutable']['repository']['files'][str(ROOT / 'dependency-lock.json')] == sha(ROOT / 'dependency-lock.json'),
         'Historical dependency manifest or current nine-package lock lacks its genuine earlier pin')
    del dep_before
    for name in ['runtime_bin', 'runtime_lib'] + [pkg['name'] for pkg in lock['packages']]:
        need(dep_after['immutable'][name] == after['immutable'][name],
             'Runtime or immutable PUBLIC Source/config changed across project-only repairs: ' + name)
    for name, previous in dep_after['existing_dependency_outputs'].items():
        current = after['existing_dependency_outputs'][name]
        need(all(current['files'].get(p) == h and current['routes'].get(p) == previous['routes'][p] for p, h in previous['files'].items())
             and all(current['namespace'].get(p) == value for p, value in previous['namespace'].items()),
             'A genuinely built dependency output changed after dependency closure: ' + name)
    # Loop variables otherwise retain the last large nested guard groups after their parent maps are released.
    current = previous = None
    del dep_after, after
    for row in dependency['dependency_outputs']:
        for part in row['parts']:
            p, _ = verified_reference(part, 'current exact built dependency part', False); inputs.append(p)
    setup_path, setup = verified_reference(dependency['dependency_setup'], 'actual unmodified nine-package setup'); inputs.append(setup_path)
    need(setup['dependency_source_checkout_pass'] is True and len(setup['packages']) == 9, 'Nine Source checkouts not actually qualified')
    by_name = {r['name']: r for r in setup['packages']}
    identities = build['qualified_dependency_identities']
    need(len(identities) == 9 and set(by_name) == {r['name'] for r in lock['packages']}, 'Dependency identity inventory differs')
    for pkg, ident, root in zip(lock['packages'], identities, package_paths):
        row = by_name[pkg['name']]
        need(all(ident[k] == pkg[k] == row[k] for k in ('name', 'url', 'rev')) and row['tracked_source_unmodified'] is True
             and Path(ident['root']).resolve() == root and ident['source_inventory'] == row['source_inventory'], 'Official dependency Source identity differs')
    bootstrap_path, bootstrap = verified_reference(build['initial_source_only_migration'], 'initial Source-only native435 origin'); inputs.append(bootstrap_path)
    need(bootstrap['schema'] == 'FRESH_NATIVE435_SOURCE_MIGRATION_BOOTSTRAP_V1' and bootstrap['bootstrap_pass'] is True
         and bootstrap['source_only_repository'] == str(ROOT) and bootstrap['official435_runtime'] == str(runtime)
         and bootstrap['initial_PROJECT_modules'] == 772 and bootstrap['baseline_written'] is False, 'Migration origin is not Source-only native435')
    # Recursively authenticate each explicit same435 partial attempt; no generic cache admission.
    validated, visiting = {}, set()
    def prior_attempt(item):
        # Every use still rechecks the exact referenced path and on-disk SHA. Only parsing is cached.
        p, _ = verified_reference(item, 'same435 closed ordinary attempt', False)
        if str(p) in validated:
            return validated[str(p)]
        value = read(p)
        need(str(p) not in visiting, 'Cyclic prior-attempt provenance'); visiting.add(str(p)); inputs.append(p)
        need(value['schema'] == build['schema'] and value['repository_root'] == str(ROOT) and value['runtime_root'] == str(runtime)
             and value['initial_source_only_migration'] == build['initial_source_only_migration'] and
             value['producer_Source'] == build['producer_Source'] and value['producer_Source_packet'] == build['producer_Source_packet']
             and value['input_guards_unchanged'] is True,
             'Prior object came from another producer/runtime/migration')
        q, prepared = verified_reference(value['configuration'], 'prior actual configuration'); inputs.append(q)
        _, files = verified_phase(value['actual_Lake_wait'], prepared['spec']['argv'], (0, 1)); inputs.extend(files)
        del prepared
        compare_build_guards(value, inputs)
        for earlier in value['qualified_prior_attempts']:
            prior_attempt(earlier)
        table_path, table = verified_reference(value['target_absence'], 'prior explicit target origin'); inputs.append(table_path)
        check_target_table(value, table)
        visiting.remove(str(p)); validated[str(p)] = value
        return value
    def check_target_table(value, table):
        roots = [Path(p).resolve() for p in value['lookup_root_order']]
        need(table['schema'] == 'NATIVE435_PROJECT_ABSENCE_OR_EXPLICIT_PRIOR_ATTEMPT_V1' and
             table['modules'] == 772 and table['roots'] == value['lookup_root_order'] and
             table['old424_objects_admitted'] is False and table['unqualified_PROJECT_objects'] == [], 'Incomplete actual target origin table')
        rows = table['rows']; pairs = {(r['module'], r['root']) for r in rows}
        need(len(rows) == len(pairs) == len(roots) * 772 and pairs == {(m, str(r)) for r in roots for m in source_by_module}, 'Target table omits or duplicates a PROJECT root')
        allowed = value['qualified_new435_objects']
        need(value['new435_prior_object_count'] == len(allowed) if 'new435_prior_object_count' in value else True, 'Prior-object count differs')
        need(table['all_absent'] is all(r['ordinary_and_all_tiers_absent'] for r in rows) and
             set(allowed) == {r['module'] for r in rows if not r['ordinary_and_all_tiers_absent']},
             'Explicit same435 prior-object table differs from actual preexisting targets')
        for row in rows:
            if row['ordinary_and_all_tiers_absent'] is True:
                need(row['state'] == 'all_serialized_tiers_absent' and row['qualified_prior_attempt'] is None, 'Absent target has false provenance')
            else:
                need(row['state'] == 'explicit_same435_closed_attempt' and Path(row['root']) == project and row['module'] in allowed,
                     'Unqualified preexisting PROJECT object')
                entry = allowed[row['module']]
                need(row['qualified_prior_attempt'] == entry['earlier_attempt'] and entry['earlier_attempt'] in value['qualified_prior_attempts'],
                     'Prior target identity differs or omitted from explicit earlier authority')
                prior = prior_attempt(entry['earlier_attempt'])
                candidates = [r for r in prior['module_outputs'] if r['module'] == row['module']]
                need(len(candidates) == 1 and candidates[0] == entry['output'], 'Admitted partial output was not genuinely recorded')
                # Sources may have been repaired between attempts; each reused module itself must match.
                need(entry['output']['Source_sha256'] == source_by_module[row['module']]['sha256']
                     if value is build else True, 'Reused module Source differs from current frozen Source')
    for item in build['qualified_prior_attempts']:
        prior_attempt(item)
    tp, table = verified_reference(build['target_absence'], 'actual target absence/prior Source qualification'); inputs.append(tp)
    check_target_table(build, table)
    rows = build['module_outputs']
    need(len(rows) == 772 and {r['module'] for r in rows} == set(source_by_module), 'Not the complete772 final outputs')
    for row in rows:
        mod = row['module']; source = source_by_module[mod]
        ordinary = project / (mod.replace('.', '/') + '.olean')
        need(row['relative_source'] == source['relative_source'] and row['Source'] == ref(ROOT / source['relative_source']) and
             row['Source_sha256'] == source['sha256'] and row['object_path'] == str(ordinary) and row['ordinary'] == ref(ordinary) and
             row['object_sha256'] == sha(ordinary) and not ordinary.is_symlink(), 'Current Source/ordinary identity differs')
        actual_parts = [Path(str(ordinary) + ext) for ext in ('', '.server', '.private') if Path(str(ordinary) + ext).exists()]
        need([ref(p) for p in actual_parts] == row['parts'] and len(actual_parts) in (1, 3), 'Final complete object parts differ')
        trace = ordinary.with_suffix('.trace')
        need(row['Lake_trace'] == ref(trace) and not trace.is_symlink(), 'Actual Lake trace changed')
        for part in actual_parts + [trace]:
            inherited[str(part.resolve(strict=True))] = sha(part)
    need({p.relative_to(project).as_posix()[:-6].replace('/', '.') for p in project.rglob('*.olean')} == set(source_by_module), 'Extra/missing PROJECT output')
    return project, inputs, inherited





def acceptance_components(args, out, runtime, public_roots, project, binaries, env, search_roots,
                          index_path, W, bases, contract, records, initial, epoch, result_path, discovery):
    source_by_module = records
    need(contract['public_owners'],
         'Zero-owner scope has no actual official collectAxioms reference control in this tool profile; require an explicit reviewed PROJECT control before acceptance')
    qualified_actual_Std3_control = False
    certs, views, evidence, owner_views = [], {}, [], {}
    for owner in contract["public_owners"]:
        cid, mod = owner["id"], owner["module"]
        work = out / "contexts" / cid
        work.mkdir(parents=True)
        for phase in ("reference", "kernel"):
            (work / phase).mkdir()
        owner_root = next((p for p in public_roots if str(p / (mod.replace(".", "/") + ".olean")) == bases[mod]), None)
        need(owner_root is not None, "Owner is not in its explicit PUBLIC root")
        rfile, kfile = work / "reference/OWNER_REFERENCE_RESULT.json", work / "kernel/OWNER_KERNEL_RESULT.json"
        suffix = [mod, str(owner["raw_unique"]), str(owner_root), str(runtime), str(out / "qualified-probe.json"), str(index_path), str(rfile), str(out / "canonical-W.json")]
        rw = run_child(cid + "_reference", [str(binaries / "PortableOwnerKernel"), "reference"] + suffix + [str(work / "reference")], work / "job_reference", env, args.minimum_memory_gib * GIB)
        reference = read(rfile)
        need(reference["actual_all_RAW_official_collectAxioms_control"] is True and reference["all_original_full_CI_Std3_safe_total_V1V2"] is True and reference["original_to_all_required_global_complete_occurrences_literal_CI"] is True, "Owner actual reference/W/control absent")
        qualified_actual_Std3_control = True
        current = view(dict(reference, kernel_owned=reference["raw_unique"]), [mod])
        kw = run_child(cid + "_kernel", [str(binaries / "PortableOwnerKernel"), "kernel"] + suffix + [str(work / "kernel")], work / "job_kernel", env, args.minimum_memory_gib * GIB)
        kernel = read(kfile)
        for key in ("actual_base_excludes_owner_and_all_RAW_roots", "official_kernel_all_RAW_replayed", "returned_full_CI_safe_total_Std3_V1V2", "positive_negative_and_literal_kernel_controls"):
            need(kernel[key] is True, "Owner native gate absent: " + key)
        need(kernel["raw_names"] == reference["raw_names"] and kernel["raw_unique"] == owner["raw_unique"] and kernel["aliases"] == [] and kernel["reachable_original_returned_full_CI_comparisons"] == len(current["v2"]), "Owner actual returned/fullCI scope differs")
        check_projections(work / "reference", work / "kernel")
        certs.append(fresh_certificate(cid, len(certs), [mod], rfile, kfile, rw, kw, W))
        owner_views[cid] = current
        evidence.append({"id": cid, "actual_reference_wait": rw, "actual_kernel_wait": kw, "reference": ref(rfile), "kernel": ref(kfile)})
    union, submitted, inverse, display = set(), set(), {}, {}
    occurrence_count, duplicate_count, checked_modules = 0, 0, set()
    for batch in contract["project_batches"]:
        cid, modules = batch["id"], batch["module_order"]
        work = out / "contexts" / cid
        work.mkdir(parents=True)
        for phase in ("reference", "kernel"):
            (work / phase).mkdir()
        rfile, kfile = work / "reference/WITNESS_REFERENCE_RESULT.json", work / "kernel/KERNEL_RESULT.json"
        config = {"id": cid, "sequence": len(certs), "module_order": modules, "object_root": str(project),
                  "current_index": str(index_path), "qualified_probe": str(out / "qualified-probe.json"),
                  "actual_source_headers": str(Path(args.project_headers).resolve()),
                  "canonical_witness_manifest": str(out / "canonical-W.json"), "canonical_manifest_sha256": W["manifest_identity"],
                  "reference_result": str(rfile), "global_selected_external_roots": [{"name": r["name"], "owner": r["actual_owner"]} for r in contract["selected_borrowed_roots"]]}
        save(work / "CONFIG.json", config)
        need(qualified_actual_Std3_control, 'No genuinely closed official Std3 reference control')
        save(work / "REGISTRY.json", {"qualified_Std3_containment_actual_reference_control": qualified_actual_Std3_control, "certificates": certs})
        small = pins([work / "CONFIG.json", work / "REGISTRY.json", out / "qualified-probe.json", out / "canonical-W.json", binaries / "SingleEnvironmentContext", Path(args.frozen_scope_contract), Path(args.lean_source_packet), Path(args.driver_source_packet), Path(args.project_headers), Path(args.discovery_result)] + source_inputs(args)[2])
        save(work / "BEFORE_SMALL_INPUT_GUARDS.json", {"all_exact": True, "files": small})
        argv = [str(binaries / "SingleEnvironmentContext"), "reference", str(work / "CONFIG.json"), str(work / "REGISTRY.json"), str(work / "reference")]
        rw = run_child(cid + "_reference", argv, work / "job_reference", env, args.minimum_memory_gib * GIB)
        reference = read(rfile)
        current = view(reference, modules)
        need((reference["raw_unique"], reference["raw_occurrences"], reference["duplicate_occurrences"]) == (batch["raw_unique"], batch["raw_occurrences"], batch["duplicate_occurrences"]), "Fresh batch RAW scope changed")
        need(reference["original_fullCI_safe_total_Std3_containment_V1V2"] is True and reference["original_to_all_required_global_complete_occurrences_literal_CI"] is True, "Actual original/fullW gates absent")
        argv[1], argv[-1] = "kernel", str(work / "kernel")
        kw = run_child(cid + "_kernel", argv, work / "job_kernel", env, args.minimum_memory_gib * GIB)
        kernel = read(kfile)
        native_project_result(reference, kernel, current, W)
        check_projections(work / "reference", work / "kernel")
        ancestry, todo = set(), list(modules)
        while todo:
            for parent in source_by_module[todo.pop()]["project_imports"]:
                if parent not in ancestry:
                    ancestry.add(parent); todo.append(parent)
        need(ancestry - set(modules) <= checked_modules, "Uncertified actual PROJECT predecessor")
        need(not (union & current["raw"]), "Cross-batch RAW duplicate escaped convex scope")
        union |= current["raw"]
        submitted |= current["owned"]
        occurrence_count += reference["raw_occurrences"]
        duplicate_count += reference["duplicate_occurrences"]
        for key, text in current["display"].items():
            need(text not in inverse or inverse[text] == key, "Global display loses typed identity")
            inverse[text], display[key] = key, text
        views[cid] = current
        checked_modules.update(modules)
        certs.append(fresh_certificate(cid, len(certs), modules, rfile, kfile, rw, kw, W))
        changed = unchanged(small)
        save(work / "AFTER_SMALL_INPUT_GUARDS.json", {"all_unchanged": not changed, "changed": changed})
        need(not changed and namespace(search_roots) == epoch, "Proof input/lookup namespace changed")
        evidence.append({"id": cid, "actual_reference_wait": rw, "actual_kernel_wait": kw, "reference": ref(rfile), "kernel": ref(kfile)})
        save(out / ("CLOSED_PREFIX_%02d.json" % len(views)), {"certificates": certs, "completed_project_batches": len(views), "whole772_acceptance": False})
    borrowed = {typed_key(r["typed_name"]) for r in contract["selected_borrowed_roots"]}
    semantic = union - borrowed
    expected = contract["expected"]
    need(checked_modules == set(contract["project_modules"]) and union == names(discovery["typed_raw_names"]) and len(union) == expected["raw_unique"] and occurrence_count == expected["raw_occurrences"] and duplicate_count == expected["exact_duplicates"], "Whole772 frozen native435 conservation failed")
    need(semantic == names(discovery["typed_owned_names"]) and len(semantic) == expected["canonical_PROJECT_roots"] and len(borrowed) == expected["canonical_borrowed_roots"] and semantic <= submitted <= union, "PROJECT root lacks genuine independent replay")
    extra = submitted - semantic
    need(extra <= borrowed and submitted == semantic | extra, "Actual replay/canonical origin partition is not covered")
    owner_by_module = {r["module"]: r["id"] for r in contract["public_owners"]}
    for row in contract["selected_borrowed_roots"]:
        need(typed_key(row["typed_name"]) in owner_views[owner_by_module[row["actual_owner"]]]["owned"], "PUBLIC root lacks prescribed genuine owner proof")
    finish_body_and_guards(args, out, runtime, public_roots, project, binaries, env, search_roots,
                           index_path, W, bases, contract, certs, display, extra, evidence, initial, epoch, result_path)



def finish_body_and_guards(args, out, runtime, public_roots, project, binaries, env, search_roots,
                           index_path, W, bases, contract, certs, display, extra, evidence, initial, epoch, result_path):
    body = out / "body"
    body.mkdir()
    headers = read(args.project_headers)
    scope = {"project_modules": [r["module"] for r in headers], "imported_modules": contract["imported_modules"],
             "raw_names": sorted(display.values()), "expected_raw_occurrences": contract["expected"]["raw_occurrences"],
             "expected_raw_exact_duplicates": contract["expected"]["exact_duplicates"], "expected_external_unique_roots": len(contract["selected_borrowed_roots"]),
             "expected_complete_parts": W["part_count"]}
    save(body / "scope.json", scope)
    bw = run_child("primary_full772_imported_body", [str(binaries / "FullImportedBody"), str(project), str(Path(args.project_headers).resolve()), str(body / "scope.json"), str(body / "PRIMARY_IMPORTED_BODY_RESULT.json")], body / "job_primary", env, args.minimum_memory_gib * GIB)
    result = read(body / "PRIMARY_IMPORTED_BODY_RESULT.json")
    need(result["primary_full772_imported_body_pass"] is True and set(result["RAW_unique_names"]) == set(display.values()) and set(result["RAW_external_unique_names"]) == {r["name"] for r in contract["selected_borrowed_roots"]}, "Primary complete body/root scope differs")
    need(set(result["reachable_names"]) == set(result["complete_witness_names"]) and result["scanned_parts"] == W["part_count"], "Primary complete body witnesses missing")
    body_evidence = [{"id": "primary", "actual_wait": bw, "result": ref(body / "PRIMARY_IMPORTED_BODY_RESULT.json")}]
    for owner in contract["public_owners"]:
        cid, mod = owner["id"], owner["module"]
        work = body / cid
        work.mkdir()
        root = next(p for p in public_roots if str(p / (mod.replace(".", "/") + ".olean")) == bases[mod])
        cert = next(c for c in certs if c["id"] == cid)
        argv = [str(binaries / "PortableOwnerKernel"), "body", mod, str(owner["raw_unique"]), str(root), str(runtime), str(out / "qualified-probe.json"), str(index_path), cert["witness_reference"], str(out / "canonical-W.json"), str(work)]
        wait = run_child(cid + "_full_imported_body", argv, work / "job_body", env, args.minimum_memory_gib * GIB)
        result = read(work / "OWNER_IMPORTED_BODY_RESULT.json")
        expected = set((Path(cert["witness_reference"]).parent / "projection/v2-names.txt").read_text(encoding="utf-8").splitlines())
        need(result["all_reachable_complete_literal_body_witnesses"] is True and result["raw_unique"] == owner["raw_unique"] and set(result["reachable_names"]) == set(result["complete_witness_names"]) == expected, "Owner complete fullRAW body/reference closure differs")
        need(names(result["typed_reachable_names"]) == names(result["typed_complete_witness_names"]) == names(read(cert["witness_reference"])["typed_V2_closure_names"]), "Owner complete body/actual reference structural Name set differs")
        body_evidence.append({"id": cid, "actual_wait": wait, "result": ref(work / "OWNER_IMPORTED_BODY_RESULT.json")})
    # Bind the bytes admitted at each actual child closure, not just a final count.
    closed = {}
    for entry in evidence + body_evidence:
        for field in ("actual_reference_wait", "actual_kernel_wait", "actual_wait", "reference", "kernel", "result"):
            if field not in entry:
                continue
            item = entry[field]
            path = Path(item["path"])
            need(sha(path) == item["sha256"], "A genuinely closed audit output changed")
            closed[str(path)] = item["sha256"]
            if "wait" in field:
                wait = read(path)
                need(wait["actual_exit"] == 0 and wait["natural_wait"] is True and wait["natural_completion"] is True and not wait["resource_stop_sent"] and wait["monitor_error"] is None, "A selected audit child was not genuinely zero")
                for stream in ("stdout", "stderr"):
                    sp = path.parent / stream
                    need(sha(sp) == wait[stream + "_sha256"], "Closed actual native stream changed")
                    closed[str(sp)] = wait[stream + "_sha256"]
    for work in sorted((out / "contexts").glob("project_batch_*")):
        before = read(work / "BEFORE_SMALL_INPUT_GUARDS.json")
        after = read(work / "AFTER_SMALL_INPUT_GUARDS.json")
        need(before["all_exact"] is True and after["all_unchanged"] is True and after["changed"] == [] and not unchanged(before["files"]), "Closed context inputs changed after admission")
        for path, digest in before["files"].items():
            need(path not in closed or closed[path] == digest, "Conflicting evidence alias")
            closed[path] = digest
        for name in ("BEFORE_SMALL_INPUT_GUARDS.json", "AFTER_SMALL_INPUT_GUARDS.json"):
            closed.update(pins([work / name]))
    need(not unchanged(closed), "Fresh proof output binding failed")
    save(out / "CLOSED_EVIDENCE_INPUT_GUARDS.json", {"all_unchanged": True, "files": closed, "files_checked": len(closed)})
    changed = unchanged(initial)
    same_namespace = namespace(search_roots) == epoch
    save(out / "AFTER_INPUT_GUARDS.json", {"all_unchanged": not changed and same_namespace, "changed": changed, "namespace_unchanged": same_namespace, "files": initial})
    need(not changed and same_namespace, "Final complete input/content/lookup guard failed")
    save(out / "STRONG_AUDIT_RESULT.json", {"schema": "NATIVE435_WHOLE772_STRONG_AUDIT_RESULT_V1", "Lean_version": "4.35.0", "fresh_whole_source_strong_audit_pass": True,
         "all_reference_and_kernel_components_actual_zero": True, "all_full_imported_body_contexts_actual_zero": True, "actual_reference_kernel_component_pairs": len(evidence), "actual_full_imported_body_contexts": len(body_evidence),
         "historical_certificate_or_project_object_reused": False, "aliases": [], "trust_level": 0,
         "modules": 772, "RAW_unique": contract["expected"]["raw_unique"], "RAW_occurrences": contract["expected"]["raw_occurrences"], "exact_duplicates": contract["expected"]["exact_duplicates"],
         "semantic_PROJECT_roots": contract["expected"]["canonical_PROJECT_roots"], "canonical_PUBLIC_borrowed_roots": len(contract["selected_borrowed_roots"]),
         "actual_PROJECT_context_replayed_unique": contract["expected"]["canonical_PROJECT_roots"] + len(extra), "PUBLIC_also_replayed": [display[x] for x in extra],
         "complete_global_import_modules": W["module_count"], "actual_complete_serialized_parts": W["part_count"],
         "actual_components": evidence, "imported_body_components": body_evidence,
         "fresh_build": ref(result_path), "before": ref(out / "BEFORE_INPUT_GUARDS.json"), "after": ref(out / "AFTER_INPUT_GUARDS.json"),
          "dependency_manifest_origin": dependency_manifest_origin(args),
         "closed_evidence_guard": ref(out / "CLOSED_EVIDENCE_INPUT_GUARDS.json"),
         "auditor_source_manifest": ref(args.lean_source_packet), "frozen_scope_contract": ref(args.frozen_scope_contract), "actual_discovery": ref(args.discovery_result),
          "Python_strong_driver_Source_packet": ref(args.driver_source_packet), "Lake_producer_Source_packet": ref(args.build_source_packet),
          "fresh_build_producer_scope": "One genuine final official Lake library target after coherent native435 generation; no per-module process waits asserted.",
         "scope": "Exact frozen native435772 Lean statements and complete reachable imported bodies; manuscript statement correspondence, old/new theorem equivalence, and publication selection are separate required release gates.", "manuscript_correspondence_or_old_new_statement_equivalence_claimed": False})


def main():
    global ROOT, AUDIT, CLAIMED_OUTPUT, NAMESPACE_EXTRA_ROOTS, HOST_STOP_MARKER
    global TASK_CLEAN_INPUT_CACHE, TASK_CACHE_CONTENT_ROOTS, TASK_CACHE_WORKSPACE_ROOT
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--stage', required=True, choices=['discover', 'freeze', 'accept'])
    for option in ['repository-root', 'lean-source-root', 'lean-source-packet', 'driver-source-packet',
                   'build-source-packet', 'build-result', 'runtime', 'project-headers', 'output']:
        parser.add_argument('--' + option, type=Path, required=True)
    for option in ['lean-source-packet', 'driver-source-packet', 'build-source-packet', 'build-result']:
        parser.add_argument('--reviewed-' + option + '-sha256', required=True)
    parser.add_argument('--public-root', type=Path, action='append', default=[])
    parser.add_argument('--discovery-result', type=Path)
    parser.add_argument('--reviewed-discovery-result-sha256')
    parser.add_argument('--frozen-scope-contract', type=Path)
    parser.add_argument('--reviewed-frozen-scope-contract-sha256')
    parser.add_argument('--minimum-memory-gib', type=float, default=2.0)
    parser.add_argument('--max-batch-modules', type=int, default=48)
    parser.add_argument('--quiescent-inputs', action='store_true', required=True)
    parser.add_argument('--host-stop-marker', type=Path)
    parser.add_argument('--task-clean-input-cache', action='store_true')
    args = parser.parse_args()
    try:
        need(sys.platform == 'linux' and sys.flags.optimize == 0 and Path('/proc/self/stat').is_file(),
             'Use Linux Python with optimization0, including WSL; no Windows/foreign native-path coercion')
        need(args.quiescent_inputs and args.minimum_memory_gib >= 1 and 1 <= args.max_batch_modules <= 772,
             'Require frozen writer namespace, >=1GiB start floor, finite batch request')
        ROOT = args.repository_root.resolve(strict=True); AUDIT = args.lean_source_root.resolve(strict=True)
        runtime = args.runtime.resolve(strict=True)
        if args.host_stop_marker is not None:
            marker = args.host_stop_marker.resolve()
            need(args.host_stop_marker.is_absolute() and str(marker).startswith('/mnt/e/'),
                 'Select an explicit E-backed host stop marker')
            need(marker.parent.is_dir(), 'Host stop-marker parent must already exist')
            HOST_STOP_MARKER = marker
            need(not os.path.lexists(HOST_STOP_MARKER), 'Host stop marker exists before stage admission')
        NAMESPACE_EXTRA_ROOTS = [runtime / 'bin', runtime / 'lib', ROOT / 'src', AUDIT]
        need(ROOT.is_dir() and AUDIT.is_dir() and runtime.is_dir(), 'Selected roots must be actual directories')
        if args.task_clean_input_cache:
            need(hasattr(os, 'posix_fadvise') and hasattr(os, 'POSIX_FADV_DONTNEED'),
                 'Selected task-clean-input-cache requires Linux POSIX_FADV_DONTNEED')
            workspace = local_path(args.build_result).resolve(strict=True).parent.parent
            need(workspace != Path(workspace.anchor) and workspace in ROOT.parents,
                 'Task cache workspace must be the selected build task enclosing the repository')
            TASK_CACHE_CONTENT_ROOTS = (ROOT, runtime)
            TASK_CACHE_WORKSPACE_ROOT = workspace
            TASK_CLEAN_INPUT_CACHE = True
        manifest, records, sources = source_inputs(args)
        build = read(args.build_result)
        project = Path(build['project_object_root']).resolve(strict=True)
        lookup = [Path(p).resolve() for p in build['lookup_root_order']]
        public = [p for p in lookup if p not in (project, runtime / 'lib/lean')]
        if args.public_root:
            need([p.resolve() for p in args.public_root] == public, 'Explicit PUBLIC order differs from actual Lake')
        project, build_inputs, inherited = qualify_lake_producer(
            args, build, args.build_result.resolve(strict=True), runtime, public, records)
        if args.stage == 'discover':
            discovery_stage(args, manifest, records, sources, project, runtime, public, inherited, build_inputs)
        else:
            need(args.discovery_result is not None and args.reviewed_discovery_result_sha256 is not None,
                 'Freeze/accept requires independently selected genuine complete discovery')
            if args.stage == 'freeze':
                need(not args.output.exists(), 'Freeze output must be fresh')
                contract = derive_contract(args, manifest, records)
                args.output.mkdir(parents=True); CLAIMED_OUTPUT = args.output.resolve()
                save(args.output / 'FROZEN_SCOPE_CONTRACT.json', contract)
                save(args.output / 'SCOPE_FREEZE_RESULT.json', {'schema': 'NATIVE435_SCOPE_FREEZE_RESULT_V1',
                     'complete_scope_rederived_and_frozen': True, 'mathematical_acceptance_claimed': False,
                     'contract': ref(args.output / 'FROZEN_SCOPE_CONTRACT.json'),
                     'actual_discovery': ref(args.discovery_result), 'current_Source_manifest': ref(ROOT / 'SOURCE_MANIFEST.json'),
                     'actual_build': ref(args.build_result), 'driver_Source_packet': ref(args.driver_source_packet)})
            else:
                need(args.frozen_scope_contract is not None and args.reviewed_frozen_scope_contract_sha256 is not None,
                     'Acceptance requires independently selected exact frozen native435 contract')
                acceptance_stage(args, manifest, records, sources, project, runtime, public, inherited, build_inputs)
        print(json.dumps({'stage': args.stage, 'stage_completed': True, 'output': str(args.output),
                          'new435_strong_acceptance_pass': args.stage == 'accept'}))
        return 0
    except BaseException as error:
        detail = type(error).__name__ + ': ' + str(error)
        if CLAIMED_OUTPUT is not None and not (CLAIMED_OUTPUT / 'HOLD.json').exists():
            save(CLAIMED_OUTPUT / 'HOLD.json', {'schema': 'NATIVE435_STRONG_AUDIT_HOLD_V1',
                 'stage': args.stage, 'whole_acceptance': False, 'error': detail,
                 'no_hidden_retry_or_historical_certificate_substitution': True})
        print('NATIVE435_STRONG_AUDIT_HOLD ' + detail, file=sys.stderr)
        return 1


if __name__ == '__main__':
    raise SystemExit(main())


