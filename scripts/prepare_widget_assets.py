#!/usr/bin/env python3
"""Install only pinned ProofWidgets JavaScript resources and their genuine trace.

No Lean/native proof object is extracted. An actual subsequent Lake check must
confirm that the upstream trace is up-to-date; this script never creates a trace.
"""
import argparse
import datetime
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import subprocess
import sys
import tarfile
import time
import urllib.request

REPO = Path(__file__).resolve().parent.parent
URL = "https://github.com/leanprover-community/ProofWidgets4/releases/download/v0.0.74/ProofWidgets4.tar.gz"
ARCHIVE_SHA = "c55e692bcf8de76c5be780666e07d0c0cd523100c86fc6eb7197c65808edff74"
ARCHIVE_BYTES = 10683009
TRACE_SHA = "6a81083435c8990216abdbd1ad87d86a34152dd22f4c4d9057fed8e2140b288c"
EXPECTED = {"index.js", "htmlDisplayPanel.js", "filterDetails.js", "rubiks.js",
            "animatedHtml.js", "penroseCanvas.js", "ofRpcMethod.js", "cancellable.js",
            "presentSelection.js", "lake.trace", "d3Graph.js", "goalTypePanel.js",
            "interactiveSvg.js", "makeEditLink.js", "penroseDisplay.js", "recharts.js",
            "htmlDisplay.js", "rbTree.js", "interactiveExpr.js", "exprPresentation.js"}


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(path):
    h = hashlib.sha256()
    with Path(path).open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()


def save(path, value):
    with Path(path).open("x", encoding="utf-8", newline="\n") as stream:
        json.dump(value, stream, indent=2)
        stream.write("\n")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--workspace-repo", type=Path, default=REPO)
    ap.add_argument("--archive", type=Path, help="Reuse the already downloaded exact archive")
    ap.add_argument("--output", type=Path, required=True)
    ap.add_argument("--git", default="git")
    args = ap.parse_args()
    repo = args.workspace_repo.resolve(strict=True)
    require(repo == REPO, "Run the intact script from its own repository")
    output = args.output.resolve()
    require((repo / "verification_results").resolve() in output.parents and not output.exists(), "Select a fresh output beneath repository/verification_results")
    package = repo / ".lake/packages/proofwidgets"
    require(package.resolve(strict=True) == package and (package / ".git").is_dir(), "Expected the actual pinned ordinary ProofWidgets checkout")
    target = package / ".lake/build/js"
    require(not (package / ".lake/build").exists(), "UI installation requires a fresh package build directory")
    lock_path = repo / "dependency-lock.json"
    lock = json.loads(lock_path.read_text(encoding="utf-8"))
    p = [p for p in lock["packages"] if p["name"] == "proofwidgets"]
    require(len(p) == 1 and p[0]["rev"] == "556caed0eadb7901e068131d1be208dd907d07a2" and p[0]["url"] == "https://github.com/leanprover-community/ProofWidgets4", "Wrong pinned widget source")
    fixed = {str(Path(__file__).resolve()): sha(__file__), str(lock_path): sha(lock_path)}
    for rel in ["lakefile.lean", "widget/package.json", "widget/package-lock.json",
                "widget/package-lock.json.trace", "widget/rollup.config.js", "widget/tsconfig.json"]:
        fixed[str(package / rel)] = sha(package / rel)
    output.mkdir(parents=True, exist_ok=False)
    save(output / "BEFORE_INPUT_GUARDS.json", {"files": fixed, "all_exact": True})
    archive, members, copied, error = None, [], {}, None
    actual_archive_sha, actual_archive_bytes = None, None
    started = datetime.datetime.now(datetime.timezone.utc).isoformat()
    tick = time.monotonic()
    try:
        env = dict(os.environ, GIT_TERMINAL_PROMPT="0", GCM_INTERACTIVE="Never")
        argv = [args.git, "-c", "core.autocrlf=false", "-c", "core.longpaths=true", "--no-optional-locks", "-C", str(package), "rev-parse", "HEAD"]
        git_started = datetime.datetime.now(datetime.timezone.utc).isoformat()
        git_tick = time.monotonic()
        with (output / "git_stdout").open("xb") as out, (output / "git_stderr").open("xb") as err:
            child = subprocess.Popen(argv, env=env, stdout=out, stderr=err, shell=False)
            code = child.wait()
        save(output / "ACTUAL_GIT_WAIT.json", {"argv": argv, "actual_pid": child.pid, "actual_exit": code, "natural_wait": True, "UTC_start": git_started, "UTC_end": datetime.datetime.now(datetime.timezone.utc).isoformat(), "monotonic_elapsed_seconds": time.monotonic() - git_tick, "stdout_sha256": sha(output / "git_stdout"), "stderr_sha256": sha(output / "git_stderr")})
        require(code == 0 and (output / "git_stdout").read_text(encoding="ascii").strip() == p[0]["rev"], "Actual widget checkout commit differs")
        if args.archive:
            archive = args.archive.resolve(strict=True)
        else:
            archive = output / "ProofWidgets4.tar.gz"
            with urllib.request.urlopen(URL) as response, archive.open("xb") as stream:
                while True:
                    block = response.read(1024 * 1024)
                    if not block:
                        break
                    stream.write(block)
        actual_archive_bytes, actual_archive_sha = archive.stat().st_size, sha(archive)
        require(actual_archive_bytes == ARCHIVE_BYTES and actual_archive_sha == ARCHIVE_SHA, "Official UI archive size/SHA mismatch")
        fixed[str(archive)] = ARCHIVE_SHA
        selected, seen = {}, set()
        with tarfile.open(archive, "r:gz") as tar:
            for member in tar.getmembers():
                name = member.name[2:] if member.name.startswith("./") else member.name
                if name in {"", "."} and member.isdir():
                    continue
                require("\\" not in name and not name.startswith("/"), "Unsafe archive path")
                parts = PurePosixPath(name).parts
                require(parts and all(x not in {".", ".."} for x in parts) and not any(":" in x for x in parts), "Unsafe archive component")
                require(name not in seen and (member.isdir() or member.isfile()), "Duplicate, symlink or non-ordinary archive entry")
                seen.add(name)
                members.append({"path": name, "bytes": member.size, "kind": "directory" if member.isdir() else "file"})
                if parts[0] != "js" or member.isdir():
                    continue
                require(len(parts) == 2 and parts[1] in EXPECTED and member.isfile(), "Unexpected selected JS resource")
                require(member.size <= 8 * 1024 * 1024, "Unexpectedly large UI resource")
                stream = tar.extractfile(member)
                require(stream is not None, "Selected UI member unreadable")
                with stream:
                    data = stream.read()
                require(len(data) == member.size, "Short UI resource")
                selected[parts[1]] = data
        require(set(selected) == EXPECTED and len(selected) == 20, "The exact twenty UI resources were not present")
        require(hashlib.sha256(selected["lake.trace"]).hexdigest() == TRACE_SHA, "Genuine UI trace changed")
        trace = json.loads(selected["lake.trace"].decode("utf-8"))
        require(trace["synthetic"] is False and trace["depHash"] == "7168413746202678165", "Wrong upstream JS build trace")
        target.mkdir(parents=True, exist_ok=False)
        for name in sorted(selected):
            path = target / name
            with path.open("xb") as stream:
                stream.write(selected[name])
            h = hashlib.sha256(selected[name]).hexdigest()
            require(sha(path) == h, "UI copy changed")
            copied[name] = {"relative_target": ".lake/packages/proofwidgets/.lake/build/js/" + name, "sha256": h, "bytes": len(selected[name])}
        save(output / "SELECTED_UI_RESOURCE_MANIFEST.json", {"archive_sha256": ARCHIVE_SHA, "files": copied})
        require(sha(archive) == ARCHIVE_SHA, "Archive changed during selection")
    except Exception as exception:
        error = repr(exception)
    changed = [p for p, h in fixed.items() if not Path(p).is_file() or sha(p) != h]
    save(output / "AFTER_INPUT_GUARDS.json", {"files": fixed, "all_unchanged": not changed, "changed": changed})
    passed = error is None and not changed and set(copied) == EXPECTED
    save(output / "RESULT.json", {"schema": "PINNED_PROOFWIDGETS_UI_ASSETS_ONLY_RESULT_V1", "UI_assets_install_pass": passed, "repository": str(repo), "installer_Source_sha256": fixed[str(Path(__file__).resolve())], "proofwidgets_source_commit": p[0]["rev"], "archive_url": URL, "archive_path": str(archive) if archive else None, "archive_sha256": actual_archive_sha, "archive_bytes": actual_archive_bytes, "expected_archive_sha256": ARCHIVE_SHA, "expected_archive_bytes": ARCHIVE_BYTES, "selected_resource_count": len(copied), "selected_files": copied, "genuine_JS_trace_sha256": TRACE_SHA, "genuine_JS_trace_copied_byteexact_not_generated": copied.get("lake.trace", {}).get("sha256") == TRACE_SHA, "no_Lean_or_native_object_extracted": True, "no_Lean_NPM_or_compiler_executed": True, "actual_Lake_trace_up_to_date_check_performed": False, "actual_Lake_trace_check_still_required": True, "input_pins_unchanged": not changed, "validation_error": error, "UTC_start": started, "UTC_end": datetime.datetime.now(datetime.timezone.utc).isoformat(), "monotonic_elapsed_seconds": time.monotonic() - tick, "whole772_acceptance": False})
    print(json.dumps({"UI_assets_install_pass": passed, "selected_resource_count": len(copied), "result": str(output / "RESULT.json"), "whole772_acceptance": False}))
    return 0 if passed else 1


if __name__ == "__main__":
    raise SystemExit(main())
