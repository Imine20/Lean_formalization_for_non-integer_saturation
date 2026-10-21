"""Qualify a clean Source-only native435 repository and its selected official runtime.

No dependency fetch, compiler, proof replay, baseline copy, mount or network.
Only the actual official lean/lake version children are launched.
"""
import argparse
import os
import re
import signal
import sys
from pathlib import Path, PurePosixPath
import portable_setup_common435 as c

RUNTIME_EXPECTATIONS_SHA = '5d2b564818b45e0946ecc866a7ef5e409b8391755967448a0fc5c9d858d859d3'
PLAN_SHA = '7fef0f57d88d493a1f69f441fb5a2847cba89d6d6701d85454ae87fe4c51e1d3'
TIERS = ('.olean', '.olean.server', '.olean.private')
MODULE = re.compile(r'[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*')


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    for key in ('workspace-root', 'repository', 'runtime', 'runtime-archive', 'output'):
        ap.add_argument('--' + key, type=Path, required=True)
    for key in ('source-manifest-sha256', 'dependency-lock-sha256',
                'reviewed-source-sha256', 'reviewed-common-sha256'):
        ap.add_argument('--' + key, required=True)
    ap.add_argument('--authorized-once', action='store_true', required=True)
    a = ap.parse_args()
    c.need(sys.platform == 'linux' and sys.flags.optimize == 0 and sys.dont_write_bytecode,
           'Native Linux Python -B, optimization0 required')
    signal.signal(signal.SIGTERM, c.requested_stop)
    workspace = c.real_directory(a.workspace_root)
    repo, runtime = c.real_directory(a.repository), c.real_directory(a.runtime)
    c.within(repo, workspace)
    c.need(not a.output.is_relative_to(repo) and not a.output.is_relative_to(runtime),
           'Output must be separate from repository and runtime')
    selected = c.source_and_common(Path(__file__).resolve(), a.reviewed_source_sha256,
                                   a.reviewed_common_sha256)
    c.make_directory(a.output, workspace, fresh=True)
    out = a.output
    result = {'schema': 'FRESH_NATIVE435_SOURCE_MIGRATION_BOOTSTRAP_V1', 'bootstrap_pass': False,
              'source_only_repository': str(repo), 'official435_runtime': str(runtime),
              'native_workspace': str(workspace), 'Source': selected,
              'initial_PROJECT_modules': 772, 'baseline_written': False, 'GitHub_written': False,
              'dependency_or_PROJECT_build_executed': False, 'UTC_start': c.utc(),
              'validation_error': None}
    try:
        manifest_path, lock_path = repo / 'SOURCE_MANIFEST.json', repo / 'dependency-lock.json'
        c.need(c.digest(manifest_path)['sha256'] == a.source_manifest_sha256 and
               c.digest(lock_path)['sha256'] == a.dependency_lock_sha256, 'Current manifest/lock pin differs')
        manifest, lock = c.load(manifest_path), c.load(lock_path)
        plan_path = Path(__file__).with_name('NATIVE435_DEPENDENCY_PIN_PLAN.json')
        c.need(c.digest(plan_path)['sha256'] == PLAN_SHA, 'Selected exact pin-plan differs')
        plan = c.load(plan_path)
        expected_packages = plan['dependencies'] + [dict(plan['mathlib'], name='mathlib')]
        c.need(lock['schema'] == 'PUBLIC_FRACTAL_DEPENDENCY_LOCK435_V1' and
               lock['lean']['version'] == '4.35.0' and lock['patches'] == [] and
               lock['lean']['commit'] == plan['lean']['commit'] and
               lock['packages_directory'] == '.lake/packages', 'Official unpatched435 lock required')
        c.need(len(lock['packages']) == 9 and
               {(r['name'], r['url'], r['rev']) for r in lock['packages']} ==
               {(r['name'], r['url'], r['rev']) for r in expected_packages}, 'Exact nine dependency identities differ')
        c.need((repo / 'lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.35.0', 'Toolchain differs')
        lakefile = (repo / 'lakefile.lean').read_text()
        rows = manifest['source_records']
        c.need(manifest['modules'] == len(rows) == 772 and
               len({r['module'] for r in rows}) == 772, 'Exact772 module scope required')
        source_rows = []
        for r in rows:
            name = r['module']
            c.need(MODULE.fullmatch(name), 'Noncanonical PROJECT module name')
            expected = 'src/' + name.replace('.', '/') + '.lean'
            c.need(r['relative_source'] == expected and PurePosixPath(expected).as_posix() == expected,
                   'Module/source path bijection differs')
            source = repo / expected
            c.real_directory(source.parent)
            pin = c.digest(source)
            c.need(pin['bytes'] == r['bytes'] and pin['sha256'] == r['sha256'], 'Current Source differs')
            source_rows.append(dict(module=name, **pin))
            c.need(('`' + name) in lakefile, 'Full library Lake glob missing: ' + name)
        c.need({x.relative_to(repo).as_posix() for x in (repo / 'src').rglob('*.lean')} ==
               {r['relative_source'] for r in rows}, 'Source namespace not exact772')
        c.need('FractalSaturation' in lakefile and '--trust=0' in lakefile, 'Full project target/trust0 absent')
        c.need(not (repo / '.lake/build').exists() and not (repo / '.lake/build').is_symlink(),
               'PROJECT build tree must begin absent')
        packages_root = repo / '.lake/packages'
        c.need(not packages_root.exists() or
               (c.real_directory(packages_root) and not any(packages_root.iterdir())),
               'Run bootstrap before fetching dependencies')
        for parent, dirs, files in os.walk(repo, followlinks=False):
            dirs[:] = [d for d in dirs if d != '.git']
            for name in dirs + files:
                q = Path(parent) / name
                c.need(not q.is_symlink(), 'Source-only repository contains symlink')
                c.need(not name.endswith(c.ARTIFACT_SUFFIXES), 'Inherited proof/native object present')
        expected_path = Path(__file__).with_name('OFFICIAL435_RUNTIME_MEMBER_EXPECTATIONS.json')
        c.need(c.digest(expected_path)['sha256'] == RUNTIME_EXPECTATIONS_SHA, 'Runtime expectations differ')
        expected = c.load(expected_path)
        archive = c.digest(a.runtime_archive)
        c.need(archive['bytes'] == expected['official_archive_bytes'] and
               archive['sha256'] == expected['official_archive_sha256'], 'Official435 archive pin mismatch')
        checks = []
        c.need(len(expected['selected_members']) == 43, 'Exact original selected43 runtime scope required')
        for row in expected['selected_members']:
            q = runtime / row['relative']
            c.real_directory(q.parent)
            if 'symlink' in row:
                c.need(q.is_symlink() and os.readlink(q) == row['symlink'] and
                       q.resolve(strict=True).is_relative_to(runtime), 'Runtime symlink route differs')
                checks.append(dict(row, actual_symlink=os.readlink(q), match=True))
            else:
                pin = c.digest(q)
                c.need(pin['bytes'] == row['bytes'] and pin['sha256'] == row['sha256'], 'Runtime member differs')
                checks.append(dict(row, actual=pin, match=True))
        c.need(c.digest(runtime / 'bin/lean')['sha256'] == lock['lean']['compiler_sha256']['linux'],
               'Official compiler differs from lock')
        absence = []
        for root in (repo / '.lake/build/lib/lean', runtime / 'lib/lean'):
            for r in rows:
                for suffix in TIERS:
                    q = root / (r['module'].replace('.', '/') + suffix)
                    c.need(not q.exists() and not q.is_symlink(), 'PROJECT object inherited in lookup root')
                    absence.append(str(q))
        c.save(out / 'INITIAL_PROJECT_ABSENCE.json', {'schema': 'SOURCE_ONLY_INITIAL_PROJECT_ABSENCE_V1',
               'project_modules': 772, 'paths': absence, 'all_absent': True})
        c.save(out / 'PROJECT_SOURCE_INPUTS.json', {'schema': 'SOURCE_ONLY_PROJECT772_INPUTS_V1', 'files': source_rows})
        env = c.task_environment(out)
        (out / 'jobs').mkdir()
        waits = []
        for tool in ('lean', 'lake'):
            w = c.command([str(runtime / 'bin' / tool), '--version'], repo, out / 'jobs' / tool, env, 30)
            text = Path(w['stdout']['path']).read_text(encoding='utf-8', errors='strict')
            c.need('4.35.0' in text, 'Actual official tool version differs')
            waits.append(w)
        c.need(c.digest(manifest_path)['sha256'] == a.source_manifest_sha256 and
               c.digest(lock_path)['sha256'] == a.dependency_lock_sha256, 'Manifest/lock changed during bootstrap')
        c.source_and_common(Path(__file__).resolve(), a.reviewed_source_sha256, a.reviewed_common_sha256)
        result.update(bootstrap_pass=True, Source_manifest=c.digest(manifest_path),
                      dependency_lock=c.digest(lock_path), runtime_archive=archive,
                      runtime_member_expectations=c.digest(expected_path), runtime_selected_member_checks=checks,
                      runtime_executables_and_shared_libraries_reverified=43,
                      runtime_all_olean_Source_members_checked=False, actual_version_waits=waits,
                      initial_PROJECT_absence=c.digest(out / 'INITIAL_PROJECT_ABSENCE.json'),
                      PROJECT_Source_inputs=c.digest(out / 'PROJECT_SOURCE_INPUTS.json'),
                      writer_exclusion_required_during_following_phases=True)
    except BaseException as exc:
        result['validation_error'] = type(exc).__name__ + ': ' + str(exc)
        result['bootstrap_pass'] = False
    result['UTC_end'] = c.utc()
    c.save(out / 'RESULT.json', result)
    print(c.json.dumps({'bootstrap_pass': result['bootstrap_pass'], 'result': str(out / 'RESULT.json'),
                        'validation_error': result['validation_error']}))
    return 0 if result['bootstrap_pass'] else 1


if __name__ == '__main__':
    sys.exit(main())
