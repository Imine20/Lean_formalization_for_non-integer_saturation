"""Fresh, serial, trust-zero compilation of the exact public 772-module payload.

No historical PROJECT objects are copied or admitted. The supplied PUBLIC and
runtime inputs are guarded once before and once after the complete run. This
build does not itself claim independent kernel/body/manuscript acceptance.
"""
import argparse
import datetime as dt
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time

sys.dont_write_bytecode = True
REPO = Path(__file__).resolve().parent.parent
PACKET = REPO / "BUILD_SOURCE_PACKET002.json"


def require(value, message):
    if not value:
        raise RuntimeError(message)


def digest(path):
    h = hashlib.sha256()
    with Path(path).open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()


def read(path):
    return json.loads(Path(path).read_text(encoding="utf-8"))


def save(path, value):
    with Path(path).open("x", encoding="utf-8", newline="\n") as stream:
        json.dump(value, stream, indent=2)
        stream.write("\n")


def within(path, parent):
    try:
        Path(path).resolve().relative_to(Path(parent).resolve())
        return True
    except ValueError:
        return False


def native_path(path):
    text = str(Path(path).resolve())
    if os.name != "nt":
        return text
    require(len(text) > 2 and text[1] == ":", "WSL input is not a local drive path")
    return "/mnt/" + text[0].lower() + text[2:].replace("\\", "/")


def input_guard(args, manifest, runtime, public, packet, job):
    files = {}
    routes = {}
    total = 0

    def add(path):
        nonlocal total
        p = Path(path).absolute()
        require(p.is_file(), "Required input is missing: " + str(p))
        key = str(p)
        if key not in files:
            files[key] = digest(p)
            routes[key] = {"resolved": str(p.resolve()), "symlink": p.is_symlink(),
                           "link": os.readlink(p) if p.is_symlink() else None}
            total += p.stat().st_size

    for row in manifest["source_records"]:
        source = REPO / row["relative_source"]
        require(within(source, REPO / "src"), "Source escapes its isolated root")
        add(source)
        require(files[str(source.absolute())] == row["sha256"], "Source SHA changed: " + row["module"])
    for relative, expected in packet["file_pins"].items():
        source = REPO / relative
        require(within(source, REPO), "Build payload escapes repository")
        add(source)
        require(files[str(source.absolute())] == expected["sha256"], "Build Source changed: " + relative)
    add(PACKET)
    helper = REPO / "scripts/native_guard_leaf.py"
    lock = read(REPO / "dependency-lock.json")
    job.mkdir(parents=True, exist_ok=False)
    spec = {"schema": "PUBLIC772_LINUX_INPUT_GUARD_JOB_V2",
            "host_platform": os.name,
            "scan_roots": [{"native": native_path(public), "host": str(public)},
                           {"native": native_path(runtime / "lib"), "host": str(runtime / "lib")}],
            "allowed_native_roots": [native_path(public), native_path(runtime)],
            "compiler": {"native": native_path(runtime / "bin/lean"),
                         "host": str(runtime / "bin/lean"),
                         "sha256": lock["lean"]["compiler_sha256"]["linux"]},
            "project_absence_roots": [native_path(public), native_path(runtime / "lib/lean")],
            "project_modules": [row["module"] for row in manifest["source_records"]],
            "helper_Source_sha256": digest(helper)}
    save(job / "JOB_SPEC.json", spec)
    command = ["/usr/bin/python3", "-B", native_path(helper), native_path(job / "JOB_SPEC.json")]
    if os.name == "nt":
        command = ["wsl.exe", "-d", args.wsl_distribution, "--exec"] + command
    tick = time.monotonic()
    started = dt.datetime.now(dt.timezone.utc).isoformat()
    proc = subprocess.Popen(command, cwd=REPO, stdin=subprocess.DEVNULL,
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    stdout, stderr = proc.communicate()
    (job / "stdout").write_bytes(stdout)
    (job / "stderr").write_bytes(stderr)
    native = read(job / "NATIVE_INPUT_GUARD.json") if (job / "NATIVE_INPUT_GUARD.json").is_file() else None
    identity = read(job / "LINUX_PID.json") if (job / "LINUX_PID.json").is_file() else None
    wait = {"schema": "PUBLIC772_ACTUAL_LINUX_INPUT_GUARD_WAIT_V2",
            "actual_pid": proc.pid, "actual_exit": proc.returncode,
            "argv": command, "natural_wait": proc.returncode >= 0,
            "UTC_start": started, "UTC_end": dt.datetime.now(dt.timezone.utc).isoformat(),
            "monotonic_elapsed_seconds": time.monotonic() - tick,
            "native_linux_identity": identity,
            "JOB_SPEC_sha256": digest(job / "JOB_SPEC.json"),
            "helper_Source_sha256": digest(helper),
            "stdout_sha256": digest(job / "stdout"), "stderr_sha256": digest(job / "stderr"),
            "native_guard_sha256": digest(job / "NATIVE_INPUT_GUARD.json") if native else None,
            "no_Lean_or_compilation_started": True}
    save(job / "ACTUAL_WAIT.json", wait)
    require(proc.returncode == 0 and native and native["guard_pass"] is True,
            "Actual Linux input guard failed: " + str(native.get("validation_error") if native else "missing result"))
    require(identity and identity["pid"] == native["actual_linux_pid"] and
            identity["start_ticks"] == native["actual_linux_start_ticks"] and identity["start_ticks"] > 0,
            "Linux guard PID/start binding failed")
    require(native["all772_PROJECT_object_absences_checked"] is True and
            native["all_POSIX_symlinks_followed_and_recorded"] is True,
            "Incomplete Linux route/PROJECT absence guard")
    for key, sha in native["files"].items():
        require(key not in files, "Native/host guard input collision: " + key)
        files[key] = sha
    for key, route in native["routes"].items():
        require(key not in routes, "Native/host guard route collision: " + key)
        routes[key] = route
    total += native["bytes_hashed"]
    return {"schema": "PUBLIC772_COMPLETE_BUILD_INPUT_GUARD_V2",
            "files": files, "routes": routes, "files_checked": len(files),
            "bytes_hashed": total, "all772_source_pins_exact": True,
            "no_PROJECT_objects_in_supplied_PUBLIC_or_runtime": True,
            "runtime_PUBLIC_guard_backend": "one genuine Linux Python child; POSIX links followed and recorded",
            "native_guard": {"path": str(job / "NATIVE_INPUT_GUARD.json"),
                             "sha256": digest(job / "NATIVE_INPUT_GUARD.json")},
            "actual_wait": {"path": str(job / "ACTUAL_WAIT.json"),
                            "sha256": digest(job / "ACTUAL_WAIT.json")},
            "UTC": dt.datetime.now(dt.timezone.utc).isoformat()}


def compile_one(args, row, output, job, runtime, public):
    source = REPO / row["relative_source"]
    require(digest(source) == row["sha256"], "Source changed before compile")
    obj = output / "project" / (row["module"].replace(".", "/") + ".olean")
    obj.parent.mkdir(parents=True, exist_ok=True)
    require(not obj.exists(), "Fresh PROJECT output already exists")
    job.mkdir(parents=True, exist_ok=False)
    temporary = job / "tmp"
    temporary.mkdir()
    env = {"LEAN_SYSROOT": native_path(runtime),
           "LEAN_PATH": ":".join(native_path(p) for p in [output / "project", public, runtime / "lib/lean"]),
           "LEAN_SRC_PATH": "", "LEAN_PLUGIN_PATH": "",
           "LD_LIBRARY_PATH": ":".join(native_path(p) for p in [runtime / "lib", runtime / "lib/lean"]),
           "TMPDIR": native_path(temporary), "TMP": native_path(temporary),
           "TEMP": native_path(temporary), "PYTHONDONTWRITEBYTECODE": "1"}
    argv = [native_path(runtime / "bin/lean"), "-j1", "--trust=0", "--json",
            "-M8192", "-DmaxHeartbeats=4000000", "--root=" + native_path(REPO / "src"),
            "-o", native_path(obj), native_path(source)]
    leaf = REPO / "scripts/native_compile_leaf.py"
    save(job / "JOB_SPEC.json", {"schema": "PUBLIC772_NATIVE_COMPILE_JOB_V1",
         "module": row["module"], "argv": argv, "native_argv": argv,
         "native_cwd": native_path(REPO), "native_environment": env,
         "Source": {"path": str(source), "sha256": row["sha256"]},
         "object_path": str(obj), "leaf_Source_sha256": digest(leaf)})
    command = ["/usr/bin/python3", "-B", native_path(leaf), native_path(job)]
    if os.name == "nt":
        command = ["wsl.exe", "-d", args.wsl_distribution, "--exec"] + command
    tick = time.monotonic()
    started = dt.datetime.now(dt.timezone.utc).isoformat()
    proc = subprocess.Popen(command, cwd=REPO, stdin=subprocess.DEVNULL,
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    helper_out, helper_err = proc.communicate()
    (job / "leaf_stdout").write_bytes(helper_out)
    (job / "leaf_stderr").write_bytes(helper_err)
    usage = read(job / "LEAF_RUSAGE.json") if (job / "LEAF_RUSAGE.json").is_file() else None
    wait = {"schema": "PUBLIC772_ACTUAL_NATIVE_COMPILE_WAIT_V1",
            "module": row["module"], "actual_pid": proc.pid,
            "actual_exit": proc.returncode, "argv": command,
            "natural_wait": proc.returncode >= 0,
            "UTC_start": started, "UTC_end": dt.datetime.now(dt.timezone.utc).isoformat(),
            "monotonic_elapsed_seconds": time.monotonic() - tick, "leaf": usage,
            "resource_stop_attempted": False, "resource_stop_sent": False,
            "stdout_sha256": digest(job / "stdout") if (job / "stdout").is_file() else None,
            "stderr_sha256": digest(job / "stderr") if (job / "stderr").is_file() else None,
            "leaf_stdout_sha256": digest(job / "leaf_stdout"),
            "leaf_stderr_sha256": digest(job / "leaf_stderr")}
    save(job / "ACTUAL_WAIT.json", wait)
    require(proc.returncode == 0 and usage and usage["actual_exit"] == 0 and usage["natural_completion"] is True,
            "Actual native compilation failed: " + row["module"])
    pid = read(job / "LINUX_PID.json")
    require(pid["pid"] == usage["pid"] and pid["start_ticks"] and pid["argv"] == argv,
            "Native PID/start/argv binding failed")
    diagnostics = [json.loads(line) for line in (job / "stdout").read_text(encoding="utf-8").splitlines() if line.strip()]
    require(not any(d.get("severity") == "error" for d in diagnostics), "Compiler error diagnostics")
    require(not any("declaration uses 'sorry'" in json.dumps(d) or "declaration uses `sorry`" in json.dumps(d)
                    for d in diagnostics), "Compiler reported an admitted proof")
    require(obj.is_file() and digest(source) == row["sha256"], "Missing output or changed Source")
    return {"module": row["module"], "relative_source": row["relative_source"],
            "Source_sha256": row["sha256"], "object_path": str(obj), "object_sha256": digest(obj),
            "actual_wait": {"path": str(job / "ACTUAL_WAIT.json"), "sha256": digest(job / "ACTUAL_WAIT.json")},
            "native_pid": usage["pid"], "native_start_ticks": pid["start_ticks"],
            "native_exit": 0, "diagnostics": diagnostics,
            "native_seconds": usage["monotonic_elapsed_seconds"], "max_rss_KiB": usage["max_rss_KiB"]}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--runtime", type=Path, required=True)
    parser.add_argument("--public", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--wsl-distribution", default="Ubuntu")
    parser.add_argument("--reviewed-build-packet-sha256", required=True)
    parser.add_argument("--authorized-full-local-build", action="store_true")
    args = parser.parse_args()
    require(args.authorized_full_local_build, "Explicit full local build authorization required")
    require(digest(PACKET) == args.reviewed_build_packet_sha256, "Wrong reviewed build packet")
    packet = read(PACKET)
    manifest = read(REPO / "SOURCE_MANIFEST.json")
    lock = read(REPO / "dependency-lock.json")
    rows = {r["module"]: r for r in manifest["source_records"]}
    order = manifest["topological_order"]
    require(len(rows) == len(order) == 772 and set(rows) == set(order), "Incomplete exact772 source set")
    seen = set()
    for name in order:
        require(set(rows[name]["project_imports"]) <= seen, "Order is not dependency-closed")
        seen.add(name)
    actual_sources = {str(p.relative_to(REPO)).replace("\\", "/") for p in (REPO / "src").rglob("*.lean")}
    require(actual_sources == {r["relative_source"] for r in rows.values()}, "Extra/missing source files")
    runtime, public, output = args.runtime.resolve(), args.public.resolve(), args.output.resolve()
    require(not output.exists(), "Build output must be entirely fresh")
    require(not any(within(output, p) for p in [runtime, public, REPO / "src"]), "Output overlaps protected inputs")
    output.mkdir(parents=True, exist_ok=False)
    (output / "project").mkdir()
    (output / "jobs").mkdir()
    tick = time.monotonic()
    summary = {"schema": "FRESH_PUBLIC772_PROJECT_BUILD_RESULT_V1",
               "UTC_start": dt.datetime.now(dt.timezone.utc).isoformat(),
               "Source_manifest": {"path": str(REPO / "SOURCE_MANIFEST.json"), "sha256": digest(REPO / "SOURCE_MANIFEST.json")},
               "build_Source_packet_sha256": args.reviewed_build_packet_sha256,
               "guard_backend": "Linux POSIX-native complete PUBLIC/runtime byte and symlink-route guards V2",
               "dependency_lock_sha256": digest(REPO / "dependency-lock.json"),
               "runtime_root": str(runtime), "public_root": str(public), "build_root": str(output / "project"),
               "expected_modules": 772, "completed_modules": 0, "module_results": [],
               "jobs": 1, "compiler_threads": 1, "trust_level": 0,
               "historical_PROJECT_objects_copied_or_reused": False,
               "PUBLIC_dependencies_freshly_built_by_this_driver": False,
               "all772_fresh_native_pass": False, "input_guards_unchanged": False,
               "validation_error": None, "strict_whole_article_acceptance": False}
    before = None
    try:
        before = input_guard(args, manifest, runtime, public, packet, output / "guard_before")
        save(output / "BEFORE_INPUT_GUARDS.json", before)
        for name in order:
            row = compile_one(args, rows[name], output, output / "jobs" / name.replace(".", "/"), runtime, public)
            summary["module_results"].append(row)
            summary["completed_modules"] += 1
            print(json.dumps({"module": name, "completed": summary["completed_modules"],
                              "actual_native_exit": 0, "native_seconds": row["native_seconds"]}), flush=True)
    except Exception as error:
        summary["validation_error"] = type(error).__name__ + ": " + str(error)
    try:
        after = input_guard(args, manifest, runtime, public, packet, output / "guard_after")
        save(output / "AFTER_INPUT_GUARDS.json", after)
        summary["input_guards_unchanged"] = before is not None and before["files"] == after["files"] and before["routes"] == after["routes"]
    except Exception as error:
        summary["after_guard_error"] = type(error).__name__ + ": " + str(error)
    summary["all772_fresh_native_pass"] = summary["completed_modules"] == 772 and summary["validation_error"] is None and summary["input_guards_unchanged"] is True
    summary["UTC_end"] = dt.datetime.now(dt.timezone.utc).isoformat()
    summary["monotonic_elapsed_seconds"] = time.monotonic() - tick
    save(output / "BUILD_RESULT.json", summary)
    print(json.dumps({k: v for k, v in summary.items() if k != "module_results"}), flush=True)
    return 0 if summary["all772_fresh_native_pass"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
