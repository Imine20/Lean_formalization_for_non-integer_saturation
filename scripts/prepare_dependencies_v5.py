#!/usr/bin/env python3
"""Fetch or qualify pinned public sources, then build the needed dependency closure.

No PROJECT object cache is read or copied. Fetch/apply success is not a build or
proof success. Run fetch, install the pinned UI assets, probe their real Lake trace,
then run the separate build stage before build_project.py. All stages
preserve genuine subprocess logs/waits in a fresh output directory.
"""
import argparse
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

REPOSITORY = Path(__file__).resolve().parent.parent
PATCHES = {
    "Mathlib/Data/NNRat/Defs.lean": "2080b9ec93281b240de9151a98ebd06519d96941083270ae4093680d1620e6c8",
    "Mathlib/Analysis/SpecialFunctions/Complex/CircleAddChar.lean": "3c58a576cc8ccdaa089fbc45ea065c6682e65408f9859ed56e5335d5ad2d9c62",
}
MATHLIB_CONFIG = {
    "lake-manifest.json": "d1208145605d20579ecc91977126e7647e0216a3f7b7d2b9a55d33d040bcd0b8",
    "lakefile.lean": "025a69a1b84f1f4b894d22fb0ac7422773468b1f93cda4372aa6be90bc3cdebe",
    "lean-toolchain": "42779d67b81608af8a12aa4328d2ab47ca201925b3b2bd68369587b5340bb434",
}


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(path):
    h = hashlib.sha256()
    with Path(path).open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()


def read(path):
    return json.loads(Path(path).read_text(encoding="utf-8", errors="strict"))


def save(path, value):
    with Path(path).open("x", encoding="utf-8", newline="\n") as stream:
        json.dump(value, stream, indent=2)
        stream.write("\n")


def inside(path, root):
    path = Path(path).resolve()
    require(path == root or root in path.parents, "Path escapes the selected repository: " + str(path))
    return path


def repository_route(value):
    """Only bridge Windows drive paths and their corresponding WSL /mnt route."""
    text = str(value).replace("\\", "/").rstrip("/")
    match = re.fullmatch(r"([A-Za-z]):/(.+)", text)
    if match:
        text = "/mnt/" + match.group(1).lower() + "/" + match.group(2)
    require(text.startswith("/") and all(part not in {".", ".."} for part in text.split("/")), "Repository identity must be an absolute normalized route")
    return text


def ui_assets(repo, package_root, receipt_path, fixed):
    require(receipt_path is not None, "Probe/build requires --widget-assets-receipt")
    receipt_path = inside(receipt_path, repo)
    receipt = read(receipt_path)
    lock_path = repo / "patches/PROOFWIDGETS_UI_LOCK.json"
    require(sha(lock_path) == "7ed55c15428a03addd62df260d177b4107566d6e0c3d7d4d1d4da754d6ebfc0a", "Pinned UI resource lock changed")
    lock = read(lock_path)
    require(receipt["schema"] == "PINNED_PROOFWIDGETS_UI_ASSETS_ONLY_RESULT_V1" and receipt["UI_assets_install_pass"] is True and receipt["validation_error"] is None, "No genuine successful UI-only installation receipt")
    require(repository_route(receipt["repository"]) == repository_route(repo), "UI resources belong to another repository")
    require(receipt["installer_Source_sha256"] == sha(repo / "scripts/prepare_widget_assets.py"), "UI installation used another installer")
    require(receipt["proofwidgets_source_commit"] == lock["upstream_commit"] and receipt["archive_sha256"] == lock["archive_sha256"] and receipt["archive_bytes"] == lock["archive_bytes"], "UI upstream identity changed")
    require(receipt["no_Lean_or_native_object_extracted"] is True and receipt["genuine_JS_trace_copied_byteexact_not_generated"] is True and receipt["input_pins_unchanged"] is True, "UI-only resource qualification failed")
    expected = lock["selected_files"]
    require(len(expected) == 20 and receipt["selected_resource_count"] == 20 and set(receipt["selected_files"]) == set(expected), "Wrong UI resource set")
    directory = package_root / "proofwidgets/.lake/build/js"
    require(directory.is_dir() and not directory.is_symlink() and directory.resolve() == directory.absolute(), "UI directory is not an ordinary fixed checkout path")
    require(set(p.name for p in directory.iterdir()) == set(expected), "Unexpected UI build entries")
    for name, pin in expected.items():
        path = directory / name
        require(path.is_file() and not path.is_symlink() and path.stat().st_size == pin["bytes"] and sha(path) == pin["sha256"], "UI asset differs from pinned genuine release: " + name)
        actual = receipt["selected_files"][name]
        require(actual == {"relative_target": str(path.relative_to(repo)).replace("\\", "/"), "sha256": pin["sha256"], "bytes": pin["bytes"]}, "UI receipt target mapping changed")
        fixed[str(path)] = pin["sha256"]
    for name in (receipt_path, lock_path, repo / "scripts/prepare_widget_assets.py"):
        current = sha(name)
        require(str(name) not in fixed or fixed[str(name)] == current, "UI authority changed during execution")
        fixed[str(name)] = current
    trace = read(directory / "lake.trace")
    require(trace["synthetic"] is False and trace["depHash"] == "7168413746202678165", "Not the genuine upstream JS trace")
    return {"receipt_sha256": sha(receipt_path), "lock_sha256": sha(lock_path), "files": {name: {"sha256": pin["sha256"], "bytes": pin["bytes"]} for name, pin in expected.items()}, "trace_mtime_ns": (directory / "lake.trace").stat().st_mtime_ns}


def fresh_dependency_builds(packages, package_root):
    for package in packages:
        build = package_root / package["name"] / ".lake/build"
        if package["name"] == "proofwidgets":
            require(build.is_dir() and not build.is_symlink() and set(p.name for p in build.iterdir()) == {"js"}, "Only verified JS resources may preexist in ProofWidgets build")
        else:
            require(not build.exists(), "Dependency build requires fresh package build directories: " + package["name"])



def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--workspace-repo", type=Path, default=REPOSITORY)
    ap.add_argument("--stage", choices=["fetch", "qualify", "probe", "build"], required=True)
    ap.add_argument("--output", type=Path, required=True, help="Fresh directory beneath the selected repository")
    ap.add_argument("--fetch-receipt", type=Path, help="Genuine successful fetch or existing-checkout qualification RESULT.json, required for probe/build")
    ap.add_argument("--widget-assets-receipt", type=Path, help="Genuine successful pinned JS-only installation RESULT.json")
    ap.add_argument("--probe-receipt", type=Path, help="This script's successful standalone probe RESULT.json, required for build")
    ap.add_argument("--git", default="git")
    ap.add_argument("--lake", default="lake")
    args = ap.parse_args()
    repo = args.workspace_repo.resolve(strict=True)
    require(repo == REPOSITORY, "Run the script from its own intact repository")
    output = inside(args.output, repo)
    require((repo / "verification_results").resolve() in output.parents, "Output must be beneath repository/verification_results, outside source/dependency inputs")
    require(output != repo and not output.exists(), "Preserve existing output; select a fresh --output directory")
    lock_path, source_manifest = repo / "dependency-lock.json", repo / "SOURCE_MANIFEST.json"
    lock = read(lock_path)
    require(lock["schema"] == "PUBLIC_FRACTAL_DEPENDENCY_LOCK_V1", "Unexpected dependency lock schema")
    require(lock["lean"]["toolchain"] == "leanprover/lean4:v4.24.0", "Wrong pinned Lean toolchain")
    require(lock["packages_directory"] == ".lake/packages", "Unsupported dependency layout")
    packages = lock["packages"]
    require(len(packages) == 9 and len({p["name"] for p in packages}) == 9, "Exactly nine distinct packages required")
    for p in packages:
        require(re.fullmatch(r"[A-Za-z][A-Za-z0-9_-]*", p["name"]) is not None, "Unsafe package name")
        require(re.fullmatch(r"[0-9a-f]{40}", p["rev"]) is not None, "Dependency needs an exact commit")
        require(re.fullmatch(r"https://github\.com/[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+", p["url"]) is not None, "Only credential-free public GitHub URLs are accepted")
    by = {p["name"]: p for p in packages}
    require(by["mathlib"]["url"] == "https://github.com/leanprover-community/mathlib4" and by["mathlib"]["rev"] == "f897ebcf72cd16f89ab4577d0c826cd14afaafc7", "Wrong mathlib commit")
    expected_patch_records = {(p["relative_source"], p["sha256"]) for p in lock["patches"]}
    require(expected_patch_records == set(PATCHES.items()) and len(lock["patches"]) == 2, "Wrong public dependency variants")
    require(lock["mathlib_upstream_config_sha256"] == MATHLIB_CONFIG, "Wrong pinned upstream configs")
    require((repo / "lean-toolchain").read_text(encoding="utf-8").strip() == lock["lean"]["toolchain"], "Root toolchain differs")
    manifest = read(source_manifest)
    require(manifest["modules"] == 772 and len(manifest["source_records"]) == 772, "Wrong PROJECT source scope")
    project_names = {r["module"] for r in manifest["source_records"]}
    boundary = sorted({m for r in manifest["source_records"] for m in r["external_imports"]})
    require(all(re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*(\.[A-Za-z_][A-Za-z0-9_]*)*", m) for m in boundary), "Unsafe external module name")
    require(not (set(boundary) & project_names), "PROJECT name entered dependency boundary")
    # This exact source selection has 185 explicit Mathlib boundary modules.
    # Implicit Init is supplied by the official pinned toolchain, not rebuilt here.
    require(len(boundary) == 185 and all(m.startswith("Mathlib.") for m in boundary), "External boundary changed; review before building")
    source_inputs = [Path(__file__).resolve(), lock_path, source_manifest, repo / "lakefile.lean", repo / "lake-manifest.json", repo / "lean-toolchain", repo / "patches/PATCH_MANIFEST.json", repo / "patches/LICENSE.mathlib"]
    for rel, expected in PATCHES.items():
        p = inside(repo / "patches" / rel, repo)
        require(sha(p) == expected, "Bundled patch source changed: " + rel)
        source_inputs.append(p)
    fixed = {str(p): sha(p) for p in source_inputs}
    package_root = inside(repo / ".lake/packages", repo)
    ui_before, probe, actual_lake, compiler_pin = None, None, None, None
    if args.stage == "fetch":
        require(all(not (package_root / p["name"]).exists() for p in packages), "Fetch requires all nine fresh package paths; do not overwrite or clean previous work")
    elif args.stage == "qualify":
        # A relocated source checkout is not a new network fetch. Exclude every
        # generated Lake cache before transfer, including compiled config files
        # whose embedded __dir__ might still refer to the old repository root.
        require(package_root.is_dir() and not package_root.is_symlink(), "Qualify requires the nine actual existing source checkouts")
        require(set(p.name for p in package_root.parent.iterdir()) == {"packages"}, "Relocation must exclude old root Lake configuration caches")
        require(all(not (package_root / p["name"] / ".lake").exists() for p in packages), "Relocation must exclude every generated package .lake cache; install UI after qualification")
    else:
        require(args.fetch_receipt is not None, "Probe/build requires --fetch-receipt")
        fetch_path = inside(args.fetch_receipt, repo)
        fetch = read(fetch_path)
        fetched = fetch["stage"] == "fetch" and fetch["fetch_apply_pass"] is True
        qualified = fetch["stage"] == "qualify" and fetch["existing_checkout_qualification_pass"] is True
        require((fetched or qualified) and fetch["validation_error"] is None and fetch["input_pins_unchanged"] is True, "No genuine successful fetch/apply or existing-checkout qualification receipt")
        if qualified:
            require(fetch["schema"] == "PUBLIC_PINNED_DEPENDENCY_PREPARATION_RESULT_V2" and fetch["preparation_Source_sha256"] == sha(Path(__file__).resolve()), "Qualification used another bootstrap Source")
        require(repository_route(fetch["repository"]) == repository_route(repo) and fetch["dependency_lock_sha256"] == sha(lock_path), "Fetch receipt belongs to another dependency selection")
        require(fetch["source_manifest_sha256"] == sha(source_manifest), "Fetch used another PROJECT selection")
        fixed[str(fetch_path)] = sha(fetch_path)
        ui_before = ui_assets(repo, package_root, args.widget_assets_receipt, fixed)
        fresh_dependency_builds(packages, package_root)
        require(sys.platform.startswith("linux"), "Probe/build requires the official pinned Linux toolchain")
        actual_lake = Path(args.lake)
        require(actual_lake.is_absolute() and actual_lake.is_file(), "Pass the absolute pinned Linux runtime/bin/lake")
        actual_lake = actual_lake.resolve(strict=True)
        actual_lean = actual_lake.parent / "lean"
        compiler_pin = lock["lean"]["compiler_sha256"]["linux"]
        require(sha(actual_lean) == compiler_pin, "Pinned Linux Lean executable differs")
        fixed[str(actual_lake)] = sha(actual_lake)
        fixed[str(actual_lean)] = compiler_pin
        if args.stage == "build":
            require(args.probe_receipt is not None, "Build requires --probe-receipt; run the target-only probe first")
            probe_path = inside(args.probe_receipt, repo)
            probe = read(probe_path)
            require(probe["stage"] == "probe" and probe["actual_Lake_UI_probe_pass"] is True and probe["validation_error"] is None and probe["input_pins_unchanged"] is True, "No successful standalone UI trace probe")
            require(probe["preparation_Source_sha256"] == sha(Path(__file__).resolve()) and repository_route(probe["repository"]) == repository_route(repo), "Probe belongs to another Source/repository")
            require(probe["dependency_lock_sha256"] == sha(lock_path) and probe["source_manifest_sha256"] == sha(source_manifest) and probe["UI_assets_before"] == ui_before, "Probe selection/assets differ or genuine trace was replaced")
            require(probe["actual_Lake_path"] == str(actual_lake) and probe["actual_Lean_sha256"] == compiler_pin, "Probe toolchain differs")
            require(len(probe["UI_probe_actual_waits"]) == 1, "Probe did not execute exactly one UI target")
            item = probe["UI_probe_actual_waits"][0]
            wait_path = inside(Path(item["path"]), repo)
            require(sha(wait_path) == item["sha256"] and read(wait_path)["actual_exit"] == 0 and read(wait_path)["natural_wait"] is True, "UI probe actual wait is not genuine successful closed metadata")
            require(read(wait_path)["argv"] == [str(actual_lake), "--no-cache", "--rehash", "build", "@proofwidgets/widgetJsAll"], "Probe target differs")
            fixed[str(wait_path)] = sha(wait_path)
            fixed[str(probe_path)] = sha(probe_path)
    output.mkdir(parents=True, exist_ok=False)
    save(output / "BEFORE_INPUT_GUARDS.json", {"files": fixed, "all_exact": True})
    env = dict(os.environ)
    (output / "tmp").mkdir()
    (output / "cache").mkdir()
    env.update({"GIT_TERMINAL_PROMPT": "0", "GCM_INTERACTIVE": "Never", "LEAN_NUM_THREADS": "1", "TMPDIR": str(output / "tmp"), "TMP": str(output / "tmp"), "TEMP": str(output / "tmp"), "XDG_CACHE_HOME": str(output / "cache"), "PYTHONDONTWRITEBYTECODE": "1"})
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LEAN_PLUGIN_PATH"):
        env.pop(key, None)
    if actual_lake is not None:
        env["PATH"] = str(actual_lake.parent) + os.pathsep + env.get("PATH", "")
    waits, clones, patched, error = [], [], [], None
    ui_after, probe_waits = None, []

    def run(label, argv, cwd):
        job = output / ("%03d_" % len(waits) + label)
        job.mkdir()
        start = datetime.datetime.now(datetime.timezone.utc).isoformat()
        tick = time.monotonic()
        with (job / "stdout").open("xb") as out, (job / "stderr").open("xb") as err:
            process = subprocess.Popen(argv, cwd=cwd, env=env, stdout=out, stderr=err, shell=False)
            code = process.wait()
        record = {"argv": argv, "cwd": str(cwd), "actual_pid": process.pid, "actual_exit": code, "natural_wait": True, "signals_sent": False, "UTC_start": start, "UTC_end": datetime.datetime.now(datetime.timezone.utc).isoformat(), "monotonic_elapsed_seconds": time.monotonic() - tick, "stdout_sha256": sha(job / "stdout"), "stderr_sha256": sha(job / "stderr")}
        save(job / "ACTUAL_WAIT.json", record)
        waits.append({"path": str(job / "ACTUAL_WAIT.json"), "sha256": sha(job / "ACTUAL_WAIT.json"), **record})
        require(code == 0, label + " failed; preserve its actual logs")
        return (job / "stdout").read_bytes()

    def git(label, path, *arguments):
        return run(label, [args.git, "-c", "core.autocrlf=false", "-c", "core.longpaths=true", "-c", "credential.helper=", "-c", "core.askPass=", "--no-optional-locks", "-C", str(path), *arguments], repo)

    def qualify_package(p):
        path = inside(package_root / p["name"], repo)
        require(not path.is_symlink() and (path / ".git").is_dir(), "Expected a real fresh Git checkout")
        head = git(p["name"] + "_HEAD", path, "rev-parse", "HEAD").decode("ascii").strip()
        remote = git(p["name"] + "_remote", path, "remote", "get-url", "origin").decode("utf-8").strip()
        require(head == p["rev"] and remote == p["url"], "Dependency commit/URL changed: " + p["name"])
        changes = git(p["name"] + "_diff", path, "diff", "--name-only", "HEAD", "--").decode("utf-8").splitlines()
        untracked_sources = git(p["name"] + "_untracked_sources", path, "ls-files", "--others", "--exclude-standard", "--", "*.lean").decode("utf-8").splitlines()
        require(not untracked_sources, "Unexpected untracked dependency Lean sources: " + p["name"])
        allowed = set(PATCHES) if p["name"] == "mathlib" else set()
        require(set(changes) <= allowed, "Unexpected tracked dependency edit: " + p["name"])
        require((path / p["configFile"]).is_file(), "Pinned package config absent")
        return {"name": p["name"], "url": remote, "rev": head, "tracked_changes": changes, "config_sha256": sha(path / p["configFile"])}

    try:
        if args.stage == "fetch":
            package_root.mkdir(parents=True, exist_ok=True)
            for p in packages:
                path = inside(package_root / p["name"], repo)
                path.mkdir(exist_ok=False)
                git(p["name"] + "_init", path, "init")
                git(p["name"] + "_origin", path, "remote", "add", "origin", p["url"])
                git(p["name"] + "_fetch", path, "fetch", "--no-tags", "--depth", "1", "origin", p["rev"])
                git(p["name"] + "_checkout", path, "checkout", "--detach", "FETCH_HEAD")
                clones.append(qualify_package(p))
            mathlib = package_root / "mathlib"
            for name, expected in MATHLIB_CONFIG.items():
                require(sha(mathlib / name) == expected, "Upstream mathlib configuration differs: " + name)
            actual_manifest = read(mathlib / "lake-manifest.json")
            require({(p["name"], p["url"], p["rev"]) for p in actual_manifest["packages"]} == {(p["name"], p["url"], p["rev"]) for p in packages if p["name"] != "mathlib"}, "Eight dependent package pins differ from upstream mathlib manifest")
            for rel, expected in PATCHES.items():
                target = inside(mathlib / rel, mathlib.resolve())
                require(target.is_file() and not target.is_symlink(), "Patch target is not an ordinary source file")
                original = sha(target)
                target.write_bytes((repo / "patches" / rel).read_bytes())
                require(sha(target) == expected, "Patch copy did not match frozen source")
                patched.append({"source": rel, "upstream_source_sha256": original, "patched_source_sha256": expected})
        for p in packages:
            qualify_package(p)
        mathlib = package_root / "mathlib"
        for rel, expected in PATCHES.items():
            require(sha(mathlib / rel) == expected, "Dependency patch changed: " + rel)
        for name, expected in MATHLIB_CONFIG.items():
            require(sha(mathlib / name) == expected, "Dependency config changed: " + name)
        actual_manifest = read(mathlib / "lake-manifest.json")
        require({(p["name"], p["url"], p["rev"]) for p in actual_manifest["packages"]} == {(p["name"], p["url"], p["rev"]) for p in packages if p["name"] != "mathlib"}, "Eight dependent package pins differ from the genuine upstream manifest")
        if args.stage in {"probe", "build"}:
            version = run("lean_version", [str(actual_lake), "env", "lean", "--version"], repo).decode("utf-8")
            require("version 4.24.0" in version, "Actual Lake environment uses another Lean version")
            if args.stage == "probe":
                # This exact package target fetches only widgetJsAll, never the
                # 185 PROJECT boundary targets or their Lean build jobs.
                run("probe_widgetJsAll", [str(actual_lake), "--no-cache", "--rehash", "build", "@proofwidgets/widgetJsAll"], repo)
                probe_waits = [waits[-1]]
            else:
                # Lake --no-cache prevents package binary cache downloads.
                # --rehash observes patched sources; never use --old.
                for module in boundary:
                    run("build_" + module.replace(".", "_"), [str(actual_lake), "--no-cache", "--rehash", "build", "+" + module + ":olean"], repo)
            ui_after = ui_assets(repo, package_root, args.widget_assets_receipt, fixed)
            require(ui_after == ui_before, "Lake rewrote genuine upstream UI resources/trace; inspect the preserved failure")
            if args.stage == "probe":
                fresh_dependency_builds(packages, package_root)
            for p in packages:
                qualify_package(p)
            for rel, expected in PATCHES.items():
                require(sha(mathlib / rel) == expected, "Patch changed during dependency build")
    except Exception as exception:
        error = repr(exception)
    changed = [p for p, expected in fixed.items() if not Path(p).is_file() or sha(p) != expected]
    save(output / "AFTER_INPUT_GUARDS.json", {"files_checked": len(fixed), "changed": changed, "all_unchanged": not changed})
    passed = error is None and not changed
    result = {"schema": "PUBLIC_PINNED_DEPENDENCY_PREPARATION_RESULT_V2", "stage": args.stage, "preparation_Source_sha256": sha(Path(__file__).resolve()), "repository": str(repo), "dependency_lock_sha256": sha(lock_path), "source_manifest_sha256": sha(source_manifest), "fetch_apply_pass": passed if args.stage == "fetch" else None, "existing_checkout_qualification_pass": passed if args.stage == "qualify" else None, "network_fetch_subprocess_count": sum(1 for item in waits if "fetch" in item["argv"]), "existing_sources_rewritten_during_qualification": False if args.stage == "qualify" else None, "actual_Lake_UI_probe_pass": passed if args.stage == "probe" else None, "UI_assets_before": ui_before, "UI_assets_after": ui_after, "UI_probe_actual_waits": probe_waits, "actual_Lake_path": str(actual_lake) if actual_lake is not None else None, "actual_Lean_sha256": compiler_pin, "inherited_LEAN_PATH_and_LEAN_SYSROOT_cleared": True, "no185_dependency_builds_in_probe": args.stage == "probe", "needed_dependency_closure_build_pass": passed if args.stage == "build" else False, "all185_explicit_PROJECT_external_boundaries_built": passed and args.stage == "build", "official_runtime_provided_by_pinned_toolchain": True, "PROJECT_objects_built_or_copied": False, "no_public_binary_cache_requested": True, "sequential_Lake_invocations": True, "LEAN_NUM_THREADS_requested": 1, "strict_maximum_native_child_concurrency_claimed": False, "cloned_packages": clones, "patched_sources": patched, "actual_waits": waits, "input_pins_unchanged": not changed, "validation_error": error, "whole772_acceptance": False, "full_independent_kernel_or_imported_body_acceptance": False}
    save(output / "RESULT.json", result)
    print(json.dumps({"stage": args.stage, "pass": passed, "result": str(output / "RESULT.json"), "whole772_acceptance": False}))
    if not passed:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
