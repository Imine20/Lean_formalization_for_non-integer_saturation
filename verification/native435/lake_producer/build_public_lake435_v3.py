"""Prepare/close one complete official435 Lake build; no compiler is launched here.

The first attempt requires every PROJECT object absent. Later attempts can admit
only explicit objects from closed same-runtime attempts of this producer. A final
whole-library success is one genuine Lake parent wait, never772 invented waits.
"""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

sys.dont_write_bytecode = True
HELPER = Path(__file__).with_name('prepare_dependency_build_v2.py')
EXPECTED_HELPER_SHA256 = '1ab7cd4d5c97272fc42865c1111e39f18533142a45e28e37d2769dabf1f6e61d'
if hashlib.sha256(HELPER.read_bytes()).hexdigest() != EXPECTED_HELPER_SHA256:
    raise RuntimeError('Reviewed support Source differs')
_spec = importlib.util.spec_from_file_location('native435_build_support', HELPER)
support = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(support)
need, sha, ref, load, save = support.need, support.sha, support.ref, support.load, support.save
SCHEMA = 'FRESH_PUBLIC772_LAKE_PROJECT_BUILD_RESULT_V2_LEAN435'


def self_identity():
    fields = Path('/proc/self/stat').read_text().rsplit(')', 1)[1].split()
    return {'pid': os.getpid(), 'start_ticks': int(fields[19]), 'argv': sys.argv}


def selected_ref(path, expected):
    need(path is not None and sha(path) == expected, 'Explicit selected metadata SHA differs')
    return ref(path), load(path)


def guards(repo, runtime, packages, authority):
    value = support.guards(repo, runtime, packages, authority)
    value['schema'] = 'PUBLIC772_NATIVE435_BUILD_COMPLETE_INPUT_GUARDS_V2'
    value['files'], value['routes'] = {}, {}
    for group in ('immutable', 'existing_dependency_outputs'):
        for row in value[group].values():
            for path, digest in row['files'].items():
                need(path not in value['files'] or value['files'][path] == digest, 'Input alias differs')
                value['files'][path] = digest
            value['routes'].update(row['routes'])
    value['files'].update(value['authority'])
    value['execution'] = {'same_driver_process': self_identity(), 'Source': ref(Path(__file__).resolve()),
                          'separate_native_guard_child_claimed': False}
    return value


def compare_guards(before, after):
    unchanged = before['immutable'] == after['immutable'] and before['authority'] == after['authority']
    changes = []
    for name, old in before['existing_dependency_outputs'].items():
        new = after['existing_dependency_outputs'][name]
        for path, digest in old['files'].items():
            if new['files'].get(path) != digest or new['routes'].get(path) != old['routes'][path]:
                changes.append(path)
        for path, route in old['namespace'].items():
            if new['namespace'].get(path) != route:
                changes.append(path)
    return unchanged and not changes, sorted(set(changes))


def native_attempt(job, argv):
    wait, identity = load(job / 'ACTUAL_WAIT.json'), load(job / 'IDENTITY.json')
    need(wait['schema'] == 'MIGRATE435_NATIVE_ACTUAL_WAIT_V4', 'Reviewed runnerV4 required')
    need(identity['pid'] == wait['actual_pid'] and str(identity['start_ticks']) == str(wait['start_ticks']) and
         identity['argv'] == argv, 'Actual compiler parent identity/argv differs')
    need(not wait['final_owned_snapshot']['escaped_session_or_group_members'] and
         not wait['final_owned_snapshot']['owned_members'], 'Owned compiler descendants survived')
    for stream in ('stdout', 'stderr'):
        need(sha(job / stream) == wait[stream + '_sha256'], 'Compiler stream changed')
    return {'wait': ref(job / 'ACTUAL_WAIT.json'), 'identity': ref(job / 'IDENTITY.json'),
            'stdout': ref(job / 'stdout'), 'stderr': ref(job / 'stderr'), 'actual': wait}


def dependency_authority(repo, runtime, path, expected):
    receipt_ref, receipt = selected_ref(path, expected)
    need(receipt['schema'] == 'NATIVE435_REQUIRED_DEPENDENCY_CLOSURE_BUILD_RESULT_V1' and
         receipt['needed_dependency_closure_build_pass'] is True and
         receipt['input_guards_unchanged'] is True and receipt['validation_error'] is None,
         'Actual coherent435 dependency closure did not pass')
    need(receipt['repository'] == str(repo) and receipt['runtime_root'] == str(runtime),
         'Dependency repository/runtime differs')
    source_manifest, imports = support.current_manifest(repo, repo / 'SOURCE_MANIFEST.json',
                                                       sha(repo / 'SOURCE_MANIFEST.json'))
    targets = sorted(m for m in imports if not
                     (runtime / 'lib/lean' / (m.replace('.', '/') + '.olean')).exists())
    need(receipt['external_targets'] == targets and receipt['external_target_count'] == len(targets),
         'Current external Source boundary differs from the built closure')
    config_path = path.parent / 'CONFIG.json'
    config = load(config_path)
    need(config['Source']['sha256'] == sha(Path(config['Source']['path'])), 'Dependency producer Source changed')
    actual = support.closed_native(Path(receipt['actual_Lake_wait']['wait']['path']).parent,
                                   config['spec']['argv'])
    need(actual == receipt['actual_Lake_wait'], 'Dependency actual-wait evidence differs')
    before, after = load(Path(receipt['before']['path'])), load(Path(receipt['after']['path']))
    need(sha(Path(receipt['before']['path'])) == receipt['before']['sha256'] and
         sha(Path(receipt['after']['path'])) == receipt['after']['sha256'], 'Dependency guards changed')
    need(before['immutable'] == after['immutable'] and before['authority'] == after['authority'] and
         after['all_inputs_unchanged'] is True, 'Dependency immutable inputs changed')
    setup = load(Path(receipt['dependency_setup']['path']))
    need(sha(Path(receipt['dependency_setup']['path'])) == receipt['dependency_setup']['sha256'] and
         setup['dependency_source_checkout_pass'] is True, 'Dependency source setup changed')
    lock = load(repo / 'dependency-lock.json')
    need(lock['schema'] == 'PUBLIC_FRACTAL_DEPENDENCY_LOCK435_V1' and not lock['patches'] and
         len(lock['packages']) == 9, 'Unpatched official435 nine-package lock required')
    by_name = {row['name']: row for row in setup['packages']}
    need(set(by_name) == {row['name'] for row in lock['packages']}, 'Exact nine package membership differs')
    identities = []
    for pkg in lock['packages']:
        row = by_name[pkg['name']]
        need(row['rev'] == pkg['rev'] and row['url'] == pkg['url'] and
             row['tracked_source_unmodified'] is True, 'Qualified official dependency identity differs')
        identities.append(dict(pkg, root=str(repo / lock['packages_directory'] / pkg['name']),
                               source_inventory=row['source_inventory']))
    for output in receipt['dependency_outputs']:
        for part in output['parts']:
            need(sha(Path(part['path'])) == part['sha256'], 'Built dependency target changed')
    return source_manifest, receipt_ref, receipt, identities


def parts_for(root, module):
    base = root / (module.replace('.', '/') + '.olean')
    return [Path(str(base) + suffix) for suffix in ('', '.server', '.private')]


def output_row(repo, project, row):
    parts = parts_for(project, row['module'])
    need(parts[0].is_file() and not parts[0].is_symlink(), 'Missing/linked PROJECT ordinary object')
    trace = project / (row['module'].replace('.', '/') + '.trace')
    need(trace.is_file() and not trace.is_symlink(), 'Missing/linked official Lake module trace')
    return {'module': row['module'], 'relative_source': row['relative_source'],
            'Source': ref(repo / row['relative_source']), 'Source_sha256': row['sha256'],
            'ordinary': ref(parts[0]), 'parts': [ref(p) for p in parts if p.exists()], 'Lake_trace': ref(trace),
            'object_path': str(parts[0]), 'object_sha256': sha(parts[0])}


def prior_objects(paths, repo, runtime, records, bootstrap):
    allowed, authorities = {}, []
    current = {row['module']: row for row in records}
    for path, expected in paths:
        receipt_ref, receipt = selected_ref(Path(path), expected)
        need(receipt['schema'] == SCHEMA and receipt['repository_root'] == str(repo) and
             receipt['runtime_root'] == str(runtime) and receipt['input_guards_unchanged'] is True and
             receipt['initial_source_only_migration'] == bootstrap,
             'Earlier migration attempt has different origins or changed inputs')
        actual = native_attempt(Path(receipt['actual_Lake_wait']['wait']['path']).parent,
                                load(Path(receipt['configuration']['path']))['spec']['argv'])
        need(actual == receipt['actual_Lake_wait'] and actual['actual']['natural_wait'] is True and
             actual['actual']['actual_exit'] in (0, 1) and
             actual['actual']['natural_completion'] is (actual['actual']['actual_exit'] == 0) and
             actual['actual']['runner_exit'] == actual['actual']['actual_exit'] and
             not actual['actual']['resource_stop_requested'] and not actual['actual']['resource_stop_sent'] and
             actual['actual']['monitor_error'] is None and actual['actual']['stop_error'] is None,
             'Earlier attempt is not a closed ordinary compiler attempt')
        need(sha(Path(receipt['producer_Source']['path'])) == receipt['producer_Source']['sha256'] ==
             sha(Path(__file__).resolve()),
             'Earlier reviewed producer Source changed')
        for row in receipt['module_outputs']:
            if row['module'] not in current or row['Source_sha256'] != current[row['module']]['sha256']:
                continue
            if all(Path(p['path']).exists() and sha(Path(p['path'])) == p['sha256']
                   for p in row['parts'] + [row['Lake_trace']]):
                allowed[row['module']] = {'earlier_attempt': receipt_ref, 'output': row}
        authorities.append(receipt_ref)
    return allowed, authorities


def target_table(records, project, lookup, allowed):
    rows = []
    for root in lookup:
        for row in records:
            module = row['module']
            paths = parts_for(root, module)
            existing = [p for p in paths if os.path.lexists(p)]
            qualified = root == project and module in allowed
            if existing:
                need(qualified, 'Unqualified or non-PROJECT-root PROJECT artifact: ' + str(existing[0]))
                expected = allowed[module]['output']
                need([ref(p) for p in existing] == expected['parts'], 'Qualified PROJECT parts differ')
                state = 'explicit_same435_closed_attempt'
            else:
                need(not qualified, 'Qualified object disappeared')
                state = 'all_serialized_tiers_absent'
            rows.append({'module': module, 'root': str(root), 'state': state,
                         'ordinary_and_all_tiers_absent': not existing,
                         'qualified_prior_attempt': allowed[module]['earlier_attempt'] if qualified else None})
    return {'schema': 'NATIVE435_PROJECT_ABSENCE_OR_EXPLICIT_PRIOR_ATTEMPT_V1', 'modules': 772,
            'roots': [str(p) for p in lookup], 'rows': rows,
            'unqualified_PROJECT_objects': [], 'old424_objects_admitted': False,
            'all_absent': all(r['ordinary_and_all_tiers_absent'] for r in rows)}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--action', choices=['prepare', 'close'], required=True)
    p.add_argument('--repository', type=Path, required=True)
    p.add_argument('--runtime', type=Path, required=True)
    p.add_argument('--output', type=Path, required=True)
    p.add_argument('--producer-packet', type=Path, required=True)
    p.add_argument('--reviewed-producer-packet-sha256', required=True)
    p.add_argument('--source-manifest-sha256')
    p.add_argument('--dependency-build', type=Path)
    p.add_argument('--dependency-build-sha256')
    p.add_argument('--initial-source-only-migration', type=Path)
    p.add_argument('--initial-source-only-migration-sha256')
    p.add_argument('--prior-attempt', nargs=2, action='append', default=[], metavar=('RESULT', 'SHA256'))
    p.add_argument('--actual-job', type=Path)
    p.add_argument('--name', default='full_native435_library001')
    p.add_argument('--lean-num-threads', type=int, choices=[1, 2], default=1)
    p.add_argument('--collect-independent-errors', action='store_true')
    p.add_argument('--root-confirmed-safe-boundary', action='store_true', required=True)
    a = p.parse_args()
    need(sys.platform == 'linux' and sys.flags.optimize == 0, 'Native Linux optimization0 required')
    repo, runtime = a.repository.resolve(strict=True), a.runtime.resolve(strict=True)
    output, source = a.output, Path(__file__).resolve()
    need(output.is_absolute() and output.parent.resolve(strict=True).is_relative_to(repo.parent),
         'Select fresh output within the migration workspace')
    packet_ref, packet = selected_ref(a.producer_packet, a.reviewed_producer_packet_sha256)
    for name, value in packet['file_pins'].items():
        need(sha(a.producer_packet.parent / name) == value['sha256'], 'Producer payload changed')
    need(packet['file_pins'][source.name]['sha256'] == sha(source), 'Executed unselected producer Source')
    lake = runtime / 'bin/lake'
    need(sha(runtime / 'bin/lean') == 'bf8d54e4714cc4b03d3f6bb34c83b7202b87e49c8bfcbff6895c085bb90ceb38' and
         sha(lake) == '8ba83c98f76562d03b8dbc33f1057151ba6cbb121679dde76b2260ccc90495e1',
         'Official435 compiler/Lake bytes differ')
    project = repo / '.lake/build/lib/lean'
    if a.action == 'prepare':
        need(not output.exists() and re.fullmatch('[A-Za-z0-9_]+', a.name), 'Fresh output/name required')
        manifest, _, dependency, identities = dependency_authority(repo, runtime, a.dependency_build,
                                                                   a.dependency_build_sha256)
        need(sha(repo / 'SOURCE_MANIFEST.json') == a.source_manifest_sha256, 'Current Source manifest differs')
        records = manifest['source_records']
        modules = {row['module'] for row in records}
        lakefile = (repo / 'lakefile.lean').read_text(encoding='utf-8', errors='strict')
        globs = re.findall(r'\.one `([A-Za-z_][A-Za-z0-9_.]*)', lakefile)
        need(len(globs) == len(set(globs)) == 772 and set(globs) == modules and
             'moreLeanArgs := #["--trust=0", "-DmaxHeartbeats=4000000"]' in lakefile,
             'Frozen complete772 Lake globs or explicit project trust0 differs')
        need((repo / 'lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.35.0', 'Wrong project toolchain')
        bootstrap_ref, bootstrap = selected_ref(a.initial_source_only_migration,
                                               a.initial_source_only_migration_sha256)
        need(bootstrap['schema'] == 'FRESH_NATIVE435_SOURCE_MIGRATION_BOOTSTRAP_V1' and
             bootstrap['bootstrap_pass'] is True and bootstrap['source_only_repository'] == str(repo) and
             bootstrap['official435_runtime'] == str(runtime) and bootstrap['initial_PROJECT_modules'] == 772 and
             bootstrap['baseline_written'] is False, 'Initial source-only435 migration origin differs')
        allowed, prior = prior_objects(a.prior_attempt, repo, runtime, records, bootstrap_ref)
        output.mkdir()
        for name in ('tmp', 'cache', 'home', 'config'):
            (output / name).mkdir()
        env = dict(os.environ)
        for name in ('LEAN_PATH', 'LEAN_SRC_PATH', 'LEAN_SYSROOT', 'LEAN_PLUGIN_PATH'):
            env.pop(name, None)
        selected = {'PATH': str(runtime / 'bin') + ':/usr/bin:/bin', 'LEAN_NUM_THREADS': str(a.lean_num_threads),
                    'HOME': str(output / 'home'), 'TMPDIR': str(output / 'tmp'), 'TMP': str(output / 'tmp'),
                    'TEMP': str(output / 'tmp'), 'XDG_CACHE_HOME': str(output / 'cache'),
                    'XDG_CONFIG_HOME': str(output / 'config'), 'MATHLIB_NO_CACHE_ON_UPDATE': '1',
                    'PYTHONOPTIMIZE': '0', 'PYTHONDONTWRITEBYTECODE': '1'}
        env.update(selected)
        code = "import os,json;print(json.dumps({k:os.environ.get(k)for k in ['LEAN_PATH','LEAN_SRC_PATH','LEAN_SYSROOT','LEAN_PLUGIN_PATH','PATH','LEAN_NUM_THREADS']}))"
        argv = [str(lake), 'env', '/usr/bin/python3', '-B', '-c', code]
        tick = time.monotonic()
        with (output / 'ENVIRONMENT_stdout').open('xb') as out, (output / 'ENVIRONMENT_stderr').open('xb') as err:
            child = subprocess.Popen(argv, cwd=repo, env=env, stdin=subprocess.DEVNULL, stdout=out, stderr=err)
            rc = child.wait()
        probe = {'schema': 'NATIVE435_ACTUAL_LAKE_ENVIRONMENT_PROBE_WAIT_V1', 'argv': argv,
                 'actual_pid': child.pid, 'actual_exit': rc, 'actual_wait': True,
                 'monotonic_seconds': time.monotonic() - tick,
                 'stdout': ref(output / 'ENVIRONMENT_stdout'), 'stderr': ref(output / 'ENVIRONMENT_stderr')}
        save(output / 'ENVIRONMENT_ACTUAL_WAIT.json', probe)
        need(rc == 0, 'Genuine Lake environment probe failed')
        lookup_env = load(output / 'ENVIRONMENT_stdout')
        lookup = [(Path(x) if Path(x).is_absolute() else repo / x).resolve()
                  for x in (lookup_env['LEAN_PATH'] or '').split(os.pathsep) if x]
        if runtime / 'lib/lean' not in lookup:
            lookup.append(runtime / 'lib/lean')
        packages = load(Path(dependency['dependency_setup']['path']))['packages']
        public = [repo / '.lake/packages' / row['name'] / '.lake/build/lib/lean' for row in packages]
        need(len(lookup) == len(set(lookup)) and set(lookup) == {project, runtime / 'lib/lean', *public},
             'Actual Lake lookup roots differ from project/nine qualified packages/runtime')
        table = target_table(records, project, lookup, allowed)
        save(output / 'TARGET_ABSENCE_OR_PRIOR_ATTEMPTS.json', table)
        runner_env = {k: selected[k] for k in ('PATH', 'LEAN_NUM_THREADS')}
        runner_env['LEAN_ABORT_ON_PANIC'] = '1'
        command = ['/usr/bin/env'] + [k + '=' + v for k, v in sorted(selected.items()) if k not in runner_env]
        command += [str(lake), '--no-cache', '--rehash']
        if not a.collect_independent_errors:
            command.append('--fail-fast')
        command += ['build', 'FractalSaturation']
        spec = {'name': a.name, 'phase_kind': 'build', 'cwd': str(repo), 'argv': command, 'env': runner_env}
        authority = [source, HELPER, a.producer_packet, repo / 'SOURCE_MANIFEST.json', repo / 'dependency-lock.json',
                     a.dependency_build, a.initial_source_only_migration] + [Path(path) for path, _ in a.prior_attempt]
        before = guards(repo, runtime, packages, authority)
        save(output / 'BEFORE_INPUT_GUARDS.json', before)
        config = {'schema': 'PREPARED_NATIVE435_COMPLETE772_LAKE_BUILD_V1', 'repository_root': str(repo),
                  'runtime_root': str(runtime), 'project_object_root': str(project), 'producer_Source': ref(source),
                  'producer_Source_packet': packet_ref, 'Source_manifest': ref(repo / 'SOURCE_MANIFEST.json'),
                  'dependency_lock': ref(repo / 'dependency-lock.json'), 'dependency_build': ref(a.dependency_build),
                  'qualified_dependency_identities': identities, 'packages': packages,
                  'package_roots': [str(repo / '.lake/packages' / row['name']) for row in packages],
                  'public_roots': [str(p) for p in public], 'lookup_root_order': [str(p) for p in lookup],
                  'actual_Lake_environment': lookup_env, 'lookup_environment_probe': ref(output / 'ENVIRONMENT_ACTUAL_WAIT.json'),
                  'initial_source_only_migration': bootstrap_ref, 'qualified_prior_attempts': prior,
                  'qualified_new435_objects': allowed, 'target_absence': ref(output / 'TARGET_ABSENCE_OR_PRIOR_ATTEMPTS.json'),
                  'input_authority_paths': [str(p) for p in authority], 'spec': spec,
                  'frozen_lakefile_moreLeanArgs_trust0_verified': True, 'LEAN_NUM_THREADS_requested': a.lean_num_threads,
                  'collect_independent_errors': a.collect_independent_errors}
        save(output / 'CONFIG.json', config)
        save(output / 'LAKE_BUILD_SPEC.json', spec)
        print(json.dumps({'prepared': True, 'spec': str(output / 'LAKE_BUILD_SPEC.json'),
                          'current_modules': 772, 'qualified_same435_prior_objects': len(allowed)}))
        return 0
    config = load(output / 'CONFIG.json')
    need(config['producer_Source_packet'] == packet_ref and config['producer_Source'] == ref(source) and
         config['repository_root'] == str(repo) and config['runtime_root'] == str(runtime), 'Prepared selection differs')
    before = load(output / 'BEFORE_INPUT_GUARDS.json')
    actual = native_attempt(a.actual_job, config['spec']['argv'])
    wait = actual['actual']
    after = guards(repo, runtime, config['packages'], [Path(p) for p in config['input_authority_paths']])
    unchanged, changed = compare_guards(before, after)
    save(output / 'AFTER_INPUT_GUARDS.json', dict(after, all_inputs_unchanged=unchanged, changed_prior_inputs=changed))
    manifest = load(Path(config['Source_manifest']['path']))
    outputs, validation = [], None
    for row in manifest['source_records']:
        if parts_for(project, row['module'])[0].exists():
            try:
                need(sha(repo / row['relative_source']) == row['sha256'], 'PROJECT Source changed')
                outputs.append(output_row(repo, project, row))
            except Exception as error:
                validation = type(error).__name__ + ': ' + str(error)
                break
    natural = wait['natural_wait'] is True and wait['natural_completion'] is True and not wait['resource_stop_requested'] and not wait['resource_stop_sent'] and wait['monitor_error'] is None and wait['stop_error'] is None
    full = natural and wait['actual_exit'] == wait['runner_exit'] == 0 and unchanged and len(outputs) == 772 and validation is None
    if full:
        actual_modules = {p.relative_to(project).as_posix()[:-6].replace('/', '.') for p in project.rglob('*.olean')}
        need(actual_modules == {r['module'] for r in manifest['source_records']}, 'Complete output772 namespace differs')
        for stream in ('stdout', 'stderr'):
            text = (a.actual_job / stream).read_text(encoding='utf-8', errors='strict')
            need("declaration uses 'sorry'" not in text and 'declaration uses `sorry`' not in text, 'Compiler admitted proof')
    result = dict(config, schema=SCHEMA, configuration=ref(output / 'CONFIG.json'), actual_driver_process=self_identity(),
                  actual_Lake_wait=actual, module_outputs=outputs, before=ref(output / 'BEFORE_INPUT_GUARDS.json'),
                  after=ref(output / 'AFTER_INPUT_GUARDS.json'), input_guards_unchanged=unchanged,
                  validation_error=validation if validation else None if unchanged else 'Input byte/route changed',
                  all772_fresh_Lake_build_pass=full, expected_modules=772,
                  historical_PROJECT_objects_copied_or_reused=False, per_module_native_child_waits_claimed=False,
                  historical_PROJECT_object_policy='No old424 or outside-migration PROJECT objects; explicitly qualified same435 closed attempts are recorded separately.',
                  all772_current_Source_coherent_Lake_build_pass=full, strict_whole_article_acceptance=False,
                  freshness_scope='All772 newly compiled in this435 migration; explicitly admitted same435 partial attempts may be reused; one final coherent whole-library parent wait.',
                  new435_prior_object_count=len(config['qualified_new435_objects']),
                  no_cache_flag_requested=True, rehash_flag_requested=True)
    save(output / 'BUILD_RESULT.json', result)
    print(json.dumps({'all772_fresh_Lake_build_pass': full, 'available_module_outputs': len(outputs),
                      'actual_Lake_exit': wait['actual_exit'], 'input_guards_unchanged': unchanged}))
    return 0 if full else 1


if __name__ == '__main__':
    raise SystemExit(main())
