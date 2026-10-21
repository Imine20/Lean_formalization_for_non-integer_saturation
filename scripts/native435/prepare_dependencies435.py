"""Acquire exact official native435 dependency Sources, via genuine bundles or HTTPS Git.

No Lake, compiler, cache, NPM or patch is executed. Every checkout is fresh.
The existing dependency-closure launcher consumes the resulting setup V1 shape.
"""
import argparse
import os
import re
import signal
import sys
from pathlib import Path
import portable_setup_common435 as c

PLAN_SHA = '7fef0f57d88d493a1f69f441fb5a2847cba89d6d6701d85454ae87fe4c51e1d3'
MATHLIB_MANIFEST_SHA = '6fcb8417bf0d6056cebf3c9f9bacd4569f21f3b9c571c60649150b9118b55147'
TOOLCHAIN_SHA = 'ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c'


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    for key in ('workspace-root', 'repository', 'output'):
        ap.add_argument('--' + key, type=Path, required=True)
    for key in ('reviewed-source-sha256', 'reviewed-common-sha256', 'dependency-lock-sha256'):
        ap.add_argument('--' + key, required=True)
    ap.add_argument('--mode', choices=('bundles', 'https'), required=True)
    ap.add_argument('--bundle-manifest', type=Path)
    ap.add_argument('--bundle-manifest-sha256')
    ap.add_argument('--package-name', default='non_integer_saturation')
    ap.add_argument('--command-timeout-seconds', type=int, default=180)
    ap.add_argument('--authorized-once', action='store_true', required=True)
    a = ap.parse_args()
    c.need(sys.platform == 'linux' and sys.flags.optimize == 0 and sys.dont_write_bytecode,
           'Native Linux Python -B, optimization0 required')
    signal.signal(signal.SIGTERM, c.requested_stop)
    workspace, repo = c.real_directory(a.workspace_root), c.real_directory(a.repository)
    c.within(repo, workspace)
    c.need(not a.output.is_relative_to(repo), 'Fresh output must be outside repository')
    c.need(re.fullmatch(r'[A-Za-z_][A-Za-z0-9_]*', a.package_name) and
           1 <= a.command_timeout_seconds <= 1800, 'Invalid package name/owned timeout')
    selected = c.source_and_common(Path(__file__).resolve(), a.reviewed_source_sha256,
                                   a.reviewed_common_sha256)
    c.make_directory(a.output, workspace, fresh=True)
    output = a.output
    result = {'schema': 'LEAN435_EXACT_OFFLINE_DEPENDENCY_SOURCE_SETUP_RESULT_V1',
              'dependency_source_checkout_pass': False, 'dependency_object_build_pass': False,
              'proofwidgets_UI_resources_ready': False, 'theorem_or_strong_audit_pass': False,
              'repository': str(repo), 'Source': selected['main'], 'common_Source': selected['common'],
              'acquisition_mode': a.mode, 'method': 'Exact-commit genuine Git checkout; no archive/Git-identity fabrication',
              'UTC_start': c.utc(), 'packages': [], 'validation_error': None}
    try:
        plan_path = Path(__file__).with_name('NATIVE435_DEPENDENCY_PIN_PLAN.json')
        c.need(c.digest(plan_path)['sha256'] == PLAN_SHA, 'Selected official435 pin-plan changed')
        plan = c.load(plan_path)
        packages = plan['dependencies'] + [dict(plan['mathlib'], name='mathlib')]
        lock_path = repo / 'dependency-lock.json'
        c.need(c.digest(lock_path)['sha256'] == a.dependency_lock_sha256, 'Selected dependency lock changed')
        lock = c.load(lock_path)
        c.need(lock['schema'] == 'PUBLIC_FRACTAL_DEPENDENCY_LOCK435_V1' and lock['patches'] == [] and
               lock['lean']['version'] == '4.35.0' and lock['lean']['commit'] == plan['lean']['commit'] and
               lock['packages_directory'] == '.lake/packages', 'Exact official unpatched435 lock required')
        c.need(len(packages) == len(lock['packages']) == 9 and
               len({r['name'] for r in lock['packages']}) == 9 and
               {(r['name'], r['url'], r['rev']) for r in lock['packages']} ==
               {(r['name'], r['url'], r['rev']) for r in packages}, 'Exact nine lock identities differ')
        c.need(not (repo / '.lake/build').exists() and not (repo / '.lake/build').is_symlink(),
               'PROJECT build directory must begin absent')
        package_root = repo / '.lake/packages'
        c.make_directory(package_root, workspace)
        c.need(not any(package_root.iterdir()), 'Dependency root must begin completely empty')
        by_name, guarded_bundle_inputs = {}, []
        if a.mode == 'bundles':
            c.need(a.bundle_manifest is not None and
                   c.digest(a.bundle_manifest)['sha256'] == a.bundle_manifest_sha256,
                   'Explicit genuine shallow-bundle manifest pin required')
            authority = c.load(a.bundle_manifest)
            c.need(authority['schema'] == 'PINNED_GENUINE_SHALLOW_GIT_BUNDLES435_V2' and
                   authority['all_pass'] is True and not authority['errors'], 'Incomplete bundle authority')
            rows = authority['packages']
            c.need(len(rows) == 9 and len({r['name'] for r in rows}) == 9, 'Nine distinct genuine bundles required')
            by_name = {r['name']: r for r in rows}
            c.need(set(by_name) == {r['name'] for r in packages}, 'Bundle membership differs')
            for pkg in packages:
                row = by_name[pkg['name']]
                c.need(row['url'] == pkg['url'] and row['rev'] == pkg['rev'] and row['source_only'] is True,
                       'Bundle revision/remote/source-only claim differs')
                c.need(row['actual_waits'] and all(w['actual_wait'] is True and w['actual_exit'] == 0 and
                       w['timed_out'] is False for w in row['actual_waits']), 'Bundle acquisition not genuine closed0')
                bp, sp = Path(row['bundle_native_path']), Path(row['shallow_boundary_native_path'])
                c.need(bp.is_absolute() and sp.is_absolute(), 'Absolute local bundle/boundary paths required')
                bpin, spin = c.digest(bp), c.digest(sp)
                c.need(bpin['sha256'] == row['sha256'] and bpin['bytes'] == row['bytes'], 'Bundle bytes differ')
                c.need(spin['sha256'] == row['shallow_boundary_sha256'] and
                       spin['bytes'] == row['shallow_boundary_bytes'] and
                       row['shallow_boundary_commits'] == [pkg['rev']] and
                       sp.read_bytes().decode('ascii', errors='strict').splitlines() == [pkg['rev']],
                       'Pinned genuine single-commit shallow boundary differs')
                guarded_bundle_inputs += [bpin, spin]
            result['bundle_manifest'] = c.digest(a.bundle_manifest)
        else:
            c.need(a.bundle_manifest is None and a.bundle_manifest_sha256 is None,
                   'HTTPS and local-bundle authorities must not be mixed')
        env = c.task_environment(output)
        jobs = output / 'jobs'
        jobs.mkdir()
        counter = 0

        def git(argv, cwd):
            nonlocal counter
            counter += 1
            return c.command(['/usr/bin/git', '-c', 'credential.helper=', '-c', 'core.hooksPath=/dev/null'] + argv,
                             cwd, jobs / ('%03d' % counter), env, a.command_timeout_seconds)

        def text(wait):
            return Path(wait['stdout']['path']).read_text(encoding='utf-8', errors='strict').strip()

        result['git_binary'] = c.digest(Path('/usr/bin/git').resolve())
        result['git_version_wait'] = git(['--version'], workspace)
        for pkg in packages:
            name = pkg['name']
            c.need(re.fullmatch(r'[A-Za-z_][A-Za-z0-9_]*', name) and
                   re.fullmatch(r'[0-9a-f]{40}', pkg['rev']) and
                   pkg['url'].startswith('https://github.com/'), 'Unsafe fixed upstream Git identity')
            target = package_root / name
            target.mkdir()
            waits = [git(['init', '.'], target), git(['remote', 'add', 'origin', pkg['url']], target)]
            extra = {}
            if a.mode == 'bundles':
                row = by_name[name]
                bp, sp = Path(row['bundle_native_path']), Path(row['shallow_boundary_native_path'])
                waits += [git(['bundle', 'verify', str(bp)], target)]
                c.need(c.digest(sp)['sha256'] == row['shallow_boundary_sha256'], 'Shallow authority changed')
                with (target / '.git/shallow').open('xb') as f:
                    f.write(sp.read_bytes())
                waits += [git(['-c', 'protocol.file.allow=always', 'fetch', '--no-tags', '--no-recurse-submodules',
                               str(bp), pkg['rev']], target)]
                extra = {'bundle': c.digest(bp), 'genuine_shallow_source': c.digest(sp)}
            else:
                waits += [git(['fetch', '--depth=1', '--no-tags', '--no-recurse-submodules', 'origin', pkg['rev']], target)]
            waits += [git(['checkout', '--detach', pkg['rev']], target), git(['fsck', '--full'], target)]
            head, tree = git(['rev-parse', 'HEAD'], target), git(['rev-parse', 'HEAD^{tree}'], target)
            remote = git(['remote', 'get-url', 'origin'], target)
            status = git(['status', '--porcelain=v1', '--untracked-files=all'], target)
            tracked = git(['ls-files', '--stage'], target)
            c.need(text(head) == pkg['rev'] and text(remote) == pkg['url'] and not text(status),
                   'Actual checkout revision/remote/cleanliness differs')
            c.need(not any(line.startswith('160000 ') for line in text(tracked).splitlines()),
                   'Unpopulated submodule would omit dependency Source')
            shallow = c.digest(target / '.git/shallow')
            c.need((target / '.git/shallow').read_bytes().decode('ascii', errors='strict').splitlines() == [pkg['rev']],
                   'Actual depth1 Git boundary differs')
            if a.mode == 'bundles':
                c.need(shallow['sha256'] == row['shallow_boundary_sha256'], 'Imported shallow boundary differs')
            if name == 'mathlib':
                c.need(c.digest(target / 'lake-manifest.json')['sha256'] == MATHLIB_MANIFEST_SHA and
                       c.digest(target / 'lean-toolchain')['sha256'] == TOOLCHAIN_SHA and
                       c.load(target / 'lake-manifest.json')['packages'] == plan['dependencies'],
                       'Official Mathlib manifest/toolchain/dependency rows differ')
            inventory = c.source_inventory(target)
            invpath = output / (name + '_SOURCE_INPUTS.json')
            c.save(invpath, {'schema': 'EXACT_GIT_CHECKOUT_SOURCE_BYTE_INVENTORY_V1', 'files': inventory})
            final_status = git(['status', '--porcelain=v1', '--untracked-files=all'], target)
            c.need(not text(final_status), 'Tracked dependency Source changed during inventory')
            result['packages'].append(dict(name=name, url=pkg['url'], rev=text(head), tree=text(tree),
                   actual_Git_shallow_boundary=shallow, checkout_waits=waits,
                   identity_waits=[head, tree, remote, status, tracked, final_status],
                   source_inventory=c.digest(invpath), tracked_source_unmodified=True, **extra))
        rootrows = [dict(r, inherited=True) for r in plan['dependencies']]
        rootrows.append({'url': plan['mathlib']['url'], 'type': 'git', 'subDir': None,
                         'scope': 'leanprover-community', 'rev': plan['mathlib']['rev'], 'name': 'mathlib',
                         'manifestFile': 'lake-manifest.json', 'inputRev': plan['mathlib']['rev'],
                         'inherited': False, 'configFile': 'lakefile.lean'})
        rootmanifest = {'version': plan['upstream_manifest_version'], 'packagesDir': '.lake/packages',
                        'packages': rootrows, 'name': a.package_name, 'lakeDir': '.lake', 'fixedToolchain': True}
        mp = repo / 'lake-manifest.json'
        if mp.exists() or mp.is_symlink():
            c.need(not mp.is_symlink() and c.load(mp) == rootmanifest, 'Existing root manifest conflicts; never overwrite')
        else:
            c.save(mp, rootmanifest)
        c.need(c.digest(repo / 'lean-toolchain')['sha256'] == TOOLCHAIN_SHA, 'Root toolchain differs; never overwrite')
        for pin in guarded_bundle_inputs:
            c.need(c.digest(Path(pin['path'])) == pin, 'Bundle input changed during setup')
        if a.mode == 'bundles':
            c.need(c.digest(a.bundle_manifest)['sha256'] == a.bundle_manifest_sha256, 'Bundle manifest changed')
        c.need(c.digest(lock_path)['sha256'] == a.dependency_lock_sha256 and
               c.digest(plan_path)['sha256'] == PLAN_SHA, 'Lock/pin-plan changed')
        c.source_and_common(Path(__file__).resolve(), a.reviewed_source_sha256, a.reviewed_common_sha256)
        result.update(dependency_source_checkout_pass=True, packages_count=9,
                      dependency_lock=c.digest(lock_path), pin_plan=c.digest(plan_path),
                      root_manifest=c.digest(mp), root_toolchain=c.digest(repo / 'lean-toolchain'),
                      mathlib_patches_applied=[], Lake_or_NPM_or_cache_commands_executed=False,
                      proofwidgets_tracked_JS_and_trace_preserved_as_Source=True,
                      readiness='SOURCE_CHECKOUT_COMPLETE; actual ProofWidgets trace probe and dependency build still required')
    except BaseException as exc:
        result['validation_error'] = type(exc).__name__ + ': ' + str(exc)
        result['dependency_source_checkout_pass'] = False
    result['UTC_end'] = c.utc()
    c.save(output / 'RESULT.json', result)
    print(c.json.dumps({'dependency_source_checkout_pass': result['dependency_source_checkout_pass'],
                        'result': str(output / 'RESULT.json'), 'validation_error': result['validation_error']}))
    return 0 if result['dependency_source_checkout_pass'] else 1


if __name__ == '__main__':
    sys.exit(main())
