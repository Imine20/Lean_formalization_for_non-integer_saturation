"""Prepare/close one genuine Lake build of the current PROJECT external closure.

Run both metadata phases only at a Root-confirmed safe boundary. The emitted
SPEC is executed separately by the reviewed single-process-group phase runner.
No compiler is started by close; prepare runs only a genuine Lake environment probe.
"""
import argparse
import hashlib
import json
import os
import re
import stat
import subprocess
import sys
import time
from pathlib import Path

MODULE = re.compile(r'[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*')
TIERS = ('.olean', '.olean.server', '.olean.private')


def need(value, message):
    if not value:
        raise RuntimeError(message)


def sha(path):
    before = path.stat()
    h = hashlib.sha256()
    with path.open('rb') as f:
        for block in iter(lambda: f.read(4 * 1024 ** 2), b''):
            h.update(block)
    after = path.stat()
    fields = ('st_dev', 'st_ino', 'st_mode', 'st_size', 'st_mtime_ns', 'st_ctime_ns')
    need(all(getattr(before, k) == getattr(after, k) for k in fields), 'Input changed while hashing')
    return h.hexdigest()


def ref(path):
    return {'path': str(path), 'sha256': sha(path), 'bytes': path.stat().st_size}


def load(path):
    return json.loads(path.read_bytes().decode('utf-8', errors='strict'))


def save(path, value):
    with path.open('x', encoding='utf-8', newline='\n') as f:
        json.dump(value, f, indent=2)
        f.write('\n')
        f.flush()
        os.fsync(f.fileno())


def scan_tree(root, skip_generated, link_boundary=None):
    files, routes, namespace = {}, {}, {}
    if not root.exists():
        return {'files': files, 'routes': routes, 'namespace': {}, 'absent_root': str(root)}
    need(root.is_dir() and not root.is_symlink(), 'Input root must be a real directory')
    for parent, dirs, names in os.walk(root, followlinks=False):
        dirs[:] = sorted(d for d in dirs if d != '.git' and
                          not (skip_generated and d in {'.lake', 'verification_results', '__pycache__'}))
        for name in dirs + sorted(names):
            p = Path(parent) / name
            mode = p.lstat().st_mode
            if stat.S_ISLNK(mode):
                resolved = p.resolve(strict=True)
                need(resolved.is_relative_to(link_boundary or root), 'Input link escapes its qualified root')
                namespace[str(p)] = ['symlink', os.readlink(p)]
                routes[str(p)] = str(resolved)
                if resolved.is_file():
                    files[str(p)] = sha(p)
            elif stat.S_ISREG(mode):
                namespace[str(p)] = ['file']
                routes[str(p)] = str(p.resolve(strict=True))
                files[str(p)] = sha(p)
            elif stat.S_ISDIR(mode):
                namespace[str(p)] = ['directory']
            else:
                raise RuntimeError('Unexpected input filesystem type: ' + str(p))
    return {'files': files, 'routes': routes, 'namespace': namespace}


def guards(repo, runtime, packages, extra):
    immutable = {'repository': scan_tree(repo, True),
                 'runtime_bin': scan_tree(runtime / 'bin', False, runtime),
                 'runtime_lib': scan_tree(runtime / 'lib', False, runtime)}
    outputs = {}
    for pkg in packages:
        root = repo / '.lake' / 'packages' / pkg['name']
        immutable[pkg['name']] = scan_tree(root, True)
        outputs[pkg['name']] = scan_tree(root / '.lake' / 'build' / 'lib' / 'lean', False)
    authority = {str(p): sha(p) for p in extra}
    return {'schema': 'NATIVE435_SOURCE_RUNTIME_AND_EXISTING_DEPENDENCY_INPUT_GUARDS_V1',
            'immutable': immutable, 'existing_dependency_outputs': outputs, 'authority': authority}


def current_manifest(repo, path, expected):
    need(sha(path) == expected, 'Explicit current source manifest SHA differs')
    v = load(path)
    rows = v['source_records']
    need(v['modules'] == len(rows) == 772, 'Complete772 Source scope required')
    names = {r['module'] for r in rows}
    need(len(names) == 772, 'Duplicate module in current manifest')
    actual_paths = {p.relative_to(repo).as_posix() for p in (repo / 'src').rglob('*.lean')}
    need(actual_paths == {r['relative_source'] for r in rows}, 'Actual772 Source namespace differs')
    boundary = set()
    for row in rows:
        need(MODULE.fullmatch(row['module']), 'Unsafe PROJECT module name')
        source = repo / row['relative_source']
        need(not source.is_symlink() and source.resolve(strict=True).is_relative_to(repo / 'src'),
             'PROJECT source route escapes src')
        need(source.stat().st_size == row['bytes'] and sha(source) == row['sha256'], 'Current PROJECT Source changed')
        imports = row['project_imports'] + row['external_imports']
        need(all(MODULE.fullmatch(m) for m in imports), 'Unsafe import name')
        need(set(row['project_imports']) <= names and not set(row['external_imports']) & names,
             'Current PROJECT/external partition differs')
        need({h['module'] for h in row['header_commands']} == set(imports),
             'Header commands/import partition differ')
        boundary.update(row['external_imports'])
    return v, sorted(boundary)


def closed_native(job, expected_argv):
    w = load(job / 'ACTUAL_WAIT.json')
    identity = load(job / 'IDENTITY.json')
    need(w['schema'] == 'MIGRATE435_NATIVE_ACTUAL_WAIT_V4', 'Require reviewed actual phase runnerV4')
    need(w['actual_exit'] == w['runner_exit'] == 0 and w['natural_wait'] is True and
         w['natural_completion'] is True and not w['resource_stop_requested'] and
         not w['resource_stop_sent'] and w['monitor_error'] is None and w['stop_error'] is None,
         'Native phase did not naturally pass')
    need(identity['pid'] == w['actual_pid'] and str(identity['start_ticks']) == str(w['start_ticks']) and
         identity['argv'] == expected_argv, 'Actual native phase identity/argv differs')
    need(not w['final_owned_snapshot']['escaped_session_or_group_members'] and
         not w['final_owned_snapshot']['owned_members'], 'Phase has surviving/escaped owned processes')
    need(sha(job / 'stdout') == w['stdout_sha256'] and sha(job / 'stderr') == w['stderr_sha256'], 'Phase streams changed')
    return {'wait': ref(job / 'ACTUAL_WAIT.json'), 'identity': ref(job / 'IDENTITY.json'),
            'stdout': ref(job / 'stdout'), 'stderr': ref(job / 'stderr'), 'actual': w}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--action', choices=['prepare', 'close'], required=True)
    p.add_argument('--repository', type=Path, required=True)
    p.add_argument('--runtime', type=Path, required=True)
    p.add_argument('--output', type=Path, required=True)
    p.add_argument('--source-manifest', type=Path)
    p.add_argument('--source-manifest-sha256')
    p.add_argument('--setup-result', type=Path)
    p.add_argument('--setup-result-sha256')
    p.add_argument('--ui-probe-job', type=Path)
    p.add_argument('--lean-num-threads', type=int, choices=[1, 2], default=1)
    p.add_argument('--name', default='required_dependency_closure001')
    p.add_argument('--actual-job', type=Path)
    p.add_argument('--reviewed-source-sha256', required=True)
    p.add_argument('--root-confirmed-safe-boundary', action='store_true', required=True)
    a = p.parse_args()
    need(sys.platform == 'linux' and sys.flags.optimize == 0, 'Native Linux optimization0 required')
    source = Path(__file__).resolve()
    need(sha(source) == a.reviewed_source_sha256, 'Builder Source changed')
    repo, runtime, output = a.repository.resolve(strict=True), a.runtime.resolve(strict=True), a.output
    need(output.is_absolute() and output.parent.resolve(strict=True).is_relative_to(repo.parent),
         'Output must be inside the explicitly selected workspace')
    lake = runtime / 'bin' / 'lake'
    need(sha(runtime / 'bin' / 'lean') == 'bf8d54e4714cc4b03d3f6bb34c83b7202b87e49c8bfcbff6895c085bb90ceb38' and
         sha(lake) == '8ba83c98f76562d03b8dbc33f1057151ba6cbb121679dde76b2260ccc90495e1',
         'Selected official435 compiler/Lake differs')
    if a.action == 'prepare':
        need(not output.exists() and re.fullmatch('[A-Za-z0-9_]+', a.name), 'Fresh output/phase name required')
        need(a.setup_result is not None and sha(a.setup_result) == a.setup_result_sha256, 'Explicit setup receipt required')
        setup = load(a.setup_result)
        need(setup['dependency_source_checkout_pass'] is True and setup['repository'] == str(repo) and
             len(setup['packages']) == 9, 'Exact new435 dependency sources not qualified')
        manifest, imports = current_manifest(repo, a.source_manifest, a.source_manifest_sha256)
        packages = setup['packages']
        names = {r['module'] for r in manifest['source_records']}
        targets, runtime_imports = [], []
        for m in imports:
            rel = Path(*m.split('.'))
            if (runtime / 'lib' / 'lean' / rel.with_suffix('.olean')).exists():
                runtime_imports.append(m)
                continue
            owners = [pkg['name'] for pkg in packages if
                      (repo / '.lake' / 'packages' / pkg['name'] / rel.with_suffix('.lean')).is_file()]
            need(len(owners) == 1, 'External import has missing/ambiguous current source: ' + m)
            targets.append(m)
        need(targets and not set(targets) & names, 'Empty/contaminated external closure')
        ui_argv = [str(lake), '--no-cache', '--rehash', 'build', '@proofwidgets/widgetJsAll']
        ui = closed_native(a.ui_probe_job, ui_argv)
        output.mkdir()
        env = dict(os.environ)
        for k in ('LEAN_PATH', 'LEAN_SRC_PATH', 'LEAN_SYSROOT', 'LEAN_PLUGIN_PATH'):
            env.pop(k, None)
        for name in ('tmp', 'cache', 'home', 'config'):
            (output / name).mkdir()
        selected_env = {'PATH': str(runtime / 'bin') + ':/usr/bin:/bin',
                        'LEAN_NUM_THREADS': str(a.lean_num_threads), 'HOME': str(output / 'home'),
                        'TMPDIR': str(output / 'tmp'), 'TMP': str(output / 'tmp'), 'TEMP': str(output / 'tmp'),
                        'XDG_CACHE_HOME': str(output / 'cache'), 'XDG_CONFIG_HOME': str(output / 'config'),
                        'MATHLIB_NO_CACHE_ON_UPDATE': '1', 'PYTHONOPTIMIZE': '0', 'PYTHONDONTWRITEBYTECODE': '1'}
        env.update(selected_env)
        code = "import os,json;print(json.dumps({k:os.environ.get(k) for k in ['LEAN_PATH','LEAN_SRC_PATH','LEAN_SYSROOT','LEAN_PLUGIN_PATH','PATH','LEAN_NUM_THREADS']}))"
        argv = [str(lake), 'env', '/usr/bin/python3', '-c', code]
        tick = time.monotonic()
        with (output / 'ENVIRONMENT_stdout').open('xb') as out, (output / 'ENVIRONMENT_stderr').open('xb') as err:
            child = subprocess.Popen(argv, cwd=repo, env=env, stdin=subprocess.DEVNULL, stdout=out, stderr=err)
            rc = child.wait()
        probe = {'schema': 'NATIVE435_ACTUAL_LAKE_ENVIRONMENT_PROBE_WAIT_V1', 'argv': argv,
                 'actual_pid': child.pid, 'actual_exit': rc, 'actual_wait': True,
                 'monotonic_seconds': time.monotonic() - tick,
                 'stdout': ref(output / 'ENVIRONMENT_stdout'), 'stderr': ref(output / 'ENVIRONMENT_stderr')}
        save(output / 'ENVIRONMENT_ACTUAL_WAIT.json', probe)
        need(rc == 0, 'Actual Lake environment probe did not pass')
        lookup = load(output / 'ENVIRONMENT_stdout')
        lookup_roots = [str(Path(x).resolve()) for x in lookup['LEAN_PATH'].split(os.pathsep) if x]
        if str(runtime / 'lib' / 'lean') not in lookup_roots:
            lookup_roots.append(str(runtime / 'lib' / 'lean'))
        runner_env = {k: selected_env[k] for k in ('PATH', 'LEAN_NUM_THREADS')}
        runner_env['LEAN_ABORT_ON_PANIC'] = '1'
        task_env = [k + '=' + v for k, v in sorted(selected_env.items()) if k not in runner_env]
        command = ['/usr/bin/env'] + task_env + [str(lake), '--no-cache', '--rehash', '--fail-fast', 'build'] + ['+' + m + ':olean' for m in targets]
        spec = {'name': a.name, 'phase_kind': 'build', 'cwd': str(repo), 'argv': command, 'env': runner_env}
        extra = [source, a.source_manifest, a.setup_result]
        before = guards(repo, runtime, packages, extra)
        save(output / 'BEFORE_INPUT_GUARDS.json', before)
        config = {'schema': 'PREPARED_NATIVE435_EXTERNAL_CLOSURE_BUILD_V1', 'repository': str(repo),
                  'runtime_root': str(runtime), 'Source': ref(source), 'Source_manifest': ref(a.source_manifest),
                  'dependency_setup': ref(a.setup_result), 'UI_probe': ui, 'packages': packages,
                  'external_targets': targets, 'runtime_imports': runtime_imports, 'actual_Lake_environment': lookup,
                  'lookup_root_order': lookup_roots, 'environment_probe': ref(output / 'ENVIRONMENT_ACTUAL_WAIT.json'),
                  'input_authority_paths': [str(x) for x in extra], 'spec': spec,
                  'dependencies_compiled_with_explicit_trust0_claimed': False,
                  'dependency_trust_policy': 'Unmodified official435 package configuration, matching prior dependency build standard; independent replay remains trust0.'}
        save(output / 'CONFIG.json', config)
        save(output / 'LAKE_BUILD_SPEC.json', spec)
        print(json.dumps({'prepared': True, 'external_targets': len(targets), 'spec': str(output / 'LAKE_BUILD_SPEC.json')}))
        return 0
    config = load(output / 'CONFIG.json')
    need(config['repository'] == str(repo) and config['runtime_root'] == str(runtime) and
         config['Source']['sha256'] == a.reviewed_source_sha256, 'Prepared context/Source mismatch')
    before = load(output / 'BEFORE_INPUT_GUARDS.json')
    actual = closed_native(a.actual_job, config['spec']['argv'])
    after = guards(repo, runtime, config['packages'], [Path(x) for x in config['input_authority_paths']])
    unchanged = before['immutable'] == after['immutable'] and before['authority'] == after['authority']
    changed_objects = []
    for name, old in before['existing_dependency_outputs'].items():
        new = after['existing_dependency_outputs'][name]
        changed_objects += [p for p, h in old['files'].items() if new['files'].get(p) != h or
                           new['routes'].get(p) != old['routes'][p]]
    unchanged = unchanged and not changed_objects
    outputs = []
    for m in config['external_targets']:
        rel = Path(*m.split('.'))
        objects = [Path(root) / rel.with_suffix('.olean') for root in config['lookup_root_order']]
        found = [x for x in objects if x.is_file()]
        need(len(found) == 1, 'Built external target missing/ambiguous: ' + m)
        ordinary = found[0]
        parts = [Path(str(ordinary) + suffix) for suffix in ('', '.server', '.private')]
        outputs.append({'module': m, 'ordinary': ref(ordinary), 'parts': [ref(x) for x in parts if x.exists()]})
    save(output / 'AFTER_INPUT_GUARDS.json', dict(after, all_inputs_unchanged=unchanged,
                                               changed_existing_dependency_outputs=changed_objects))
    result = {'schema': 'NATIVE435_REQUIRED_DEPENDENCY_CLOSURE_BUILD_RESULT_V1',
              'needed_dependency_closure_build_pass': unchanged, 'repository': str(repo),
              'runtime_root': str(runtime), 'Source': ref(source), 'Source_manifest': config['Source_manifest'],
              'external_targets': config['external_targets'], 'external_target_count': len(outputs),
              'dependency_outputs': outputs, 'actual_Lake_wait': actual,
              'lookup_environment_probe': config['environment_probe'],
              'actual_Lake_environment': config['actual_Lake_environment'],
              'lookup_root_order': config['lookup_root_order'], 'dependency_setup': config['dependency_setup'],
              'before': ref(output / 'BEFORE_INPUT_GUARDS.json'), 'after': ref(output / 'AFTER_INPUT_GUARDS.json'),
              'input_guards_unchanged': unchanged, 'validation_error': None if unchanged else 'Input byte/route guard changed',
              'no_old424_PROJECT_or_dependency_objects_copied_by_this_driver': True,
              'dependencies_compiled_with_explicit_trust0_claimed': False,
              'per_target_native_child_waits_claimed': False, 'whole772_project_build_or_strong_audit_pass': False}
    save(output / 'RESULT.json', result)
    print(json.dumps({'needed_dependency_closure_build_pass': unchanged, 'external_targets': len(outputs)}))
    return 0 if unchanged else 1


if __name__ == '__main__':
    sys.exit(main())
