#!/usr/bin/env python3
"""Fetch pinned public sources, then coherently build the needed dependency closure.

No PROJECT object cache is read or copied. Fetch/apply success is not a build or
proof success. Run the separate build stage before build_project.py. Both stages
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


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--workspace-repo", type=Path, default=REPOSITORY)
    ap.add_argument("--stage", choices=["fetch", "build"], required=True)
    ap.add_argument("--output", type=Path, required=True, help="Fresh directory beneath the selected repository")
    ap.add_argument("--fetch-receipt", type=Path, help="Genuine successful fetch RESULT.json, required for build")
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
    if args.stage == "fetch":
        require(all(not (package_root / p["name"]).exists() for p in packages), "Fetch requires all nine fresh package paths; do not overwrite or clean previous work")
    else:
        require(args.fetch_receipt is not None, "Build requires --fetch-receipt")
        fetch_path = inside(args.fetch_receipt, repo)
        fetch = read(fetch_path)
        require(fetch["stage"] == "fetch" and fetch["fetch_apply_pass"] is True and fetch["validation_error"] is None, "No genuine successful fetch/apply receipt")
        require(repository_route(fetch["repository"]) == repository_route(repo) and fetch["dependency_lock_sha256"] == sha(lock_path), "Fetch receipt belongs to another dependency selection")
        require(fetch["source_manifest_sha256"] == sha(source_manifest), "Fetch used another PROJECT selection")
        fixed[str(fetch_path)] = sha(fetch_path)
        require(all(not (package_root / p["name"] / ".lake/build").exists() for p in packages), "Dependency build requires fresh build directories; stale cache reuse is not part of this source-only recipe")
    output.mkdir(parents=True, exist_ok=False)
    save(output / "BEFORE_INPUT_GUARDS.json", {"files": fixed, "all_exact": True})
    env = dict(os.environ)
    env.update({"GIT_TERMINAL_PROMPT": "0", "GCM_INTERACTIVE": "Never", "LEAN_NUM_THREADS": "1"})
    waits, clones, patched, error = [], [], [], None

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
        if args.stage == "build":
            version = run("lean_version", [args.lake, "env", "lean", "--version"], repo).decode("utf-8")
            require("version 4.24.0" in version, "Actual Lake environment uses another Lean version")
            # Lake --no-cache prevents package binary cache downloads. --rehash
            # forces traces to observe patched sources; never use --old.
            for module in boundary:
                run("build_" + module.replace(".", "_"), [args.lake, "--no-cache", "--rehash", "build", "+" + module + ":olean"], repo)
            for p in packages:
                qualify_package(p)
            for rel, expected in PATCHES.items():
                require(sha(mathlib / rel) == expected, "Patch changed during dependency build")
    except Exception as exception:
        error = repr(exception)
    changed = [p for p, expected in fixed.items() if not Path(p).is_file() or sha(p) != expected]
    save(output / "AFTER_INPUT_GUARDS.json", {"files_checked": len(fixed), "changed": changed, "all_unchanged": not changed})
    passed = error is None and not changed
    result = {"schema": "PUBLIC_PINNED_DEPENDENCY_PREPARATION_RESULT_V1", "stage": args.stage, "repository": str(repo), "dependency_lock_sha256": sha(lock_path), "source_manifest_sha256": sha(source_manifest), "fetch_apply_pass": passed if args.stage == "fetch" else None, "needed_dependency_closure_build_pass": passed if args.stage == "build" else False, "all185_explicit_PROJECT_external_boundaries_built": passed and args.stage == "build", "official_runtime_provided_by_pinned_toolchain": True, "PROJECT_objects_built_or_copied": False, "no_public_binary_cache_requested": True, "sequential_Lake_invocations": True, "LEAN_NUM_THREADS_requested": 1, "strict_maximum_native_child_concurrency_claimed": False, "cloned_packages": clones, "patched_sources": patched, "actual_waits": waits, "input_pins_unchanged": not changed, "validation_error": error, "whole772_acceptance": False, "full_independent_kernel_or_imported_body_acceptance": False}
    save(output / "RESULT.json", result)
    print(json.dumps({"stage": args.stage, "pass": passed, "result": str(output / "RESULT.json"), "whole772_acceptance": False}))
    if not passed:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
