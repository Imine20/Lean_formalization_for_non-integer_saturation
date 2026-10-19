#!/usr/bin/env python3
"""One honest fresh772 official Lake build; Linux only, no invented child waits."""
import argparse
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import stat
import subprocess
import sys
import time

sys.dont_write_bytecode = True


def need(value, message):
    if not value:
        raise RuntimeError(message)


def sha(path):
    digest = hashlib.sha256()
    with Path(path).open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(block)
    return digest.hexdigest()


def read(path):
    return json.loads(Path(path).read_text(encoding="utf-8", errors="strict"))


def save(path, value):
    with Path(path).open("x", encoding="utf-8", newline="\n") as stream:
        json.dump(value, stream, indent=2)
        stream.write("\n")


def ref(path):
    return {"path": str(Path(path)), "sha256": sha(path)}


def utc():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()


def self_identity():
    fields = Path("/proc/self/stat").read_text().rsplit(")", 1)[1].split()
    return {"pid": os.getpid(), "start_ticks": int(fields[19]), "argv": sys.argv}


def below(path, root):
    try:
        Path(path).resolve().relative_to(Path(root).resolve())
        return True
    except ValueError:
        return False


def input_guard(roots, files, allowed):
    tick, started = time.monotonic(), utc()
    result = {"schema": "FRESH_LAKE772_COMPLETE_BYTE_ROUTE_GUARD_V1", "files": {}, "routes": {}, "bytes_hashed": 0}
    allowed = [p.resolve(strict=True) for p in allowed]

    def visit(path, ancestors, source_tree=False):
        path = Path(path).absolute()
        key = str(path)
        if not os.path.lexists(path):
            result["routes"][key] = {"exists": False}
            return
        first = path.lstat()
        target = path.resolve(strict=True)
        need(any(below(target, p) for p in allowed), "Guard route escaped selected inputs: " + key)
        actual = path.stat()
        route = {"exists": True, "resolved": str(target), "symlink": stat.S_ISLNK(first.st_mode),
                 "link": os.readlink(path) if stat.S_ISLNK(first.st_mode) else None,
                 "kind": "directory" if stat.S_ISDIR(actual.st_mode) else "file"}
        need(key not in result["routes"] or result["routes"][key] == route, "Conflicting input alias")
        result["routes"][key] = route
        if stat.S_ISDIR(actual.st_mode):
            need(target not in ancestors, "Input directory link cycle")
            names = sorted(os.listdir(path))
            for name in names:
                if source_tree is True and name in (".git", ".lake"):
                    continue
                if source_tree == "configuration" and name in ("packages", "build"):
                    continue
                visit(path / name, ancestors | {target}, source_tree)
            need(names == sorted(os.listdir(path)), "Input entries changed during guard")
        else:
            need(stat.S_ISREG(actual.st_mode), "Special input file")
            before = (actual.st_dev, actual.st_ino, actual.st_size, actual.st_mtime_ns, actual.st_ctime_ns)
            digest = sha(path)
            after = path.stat()
            need(before == (after.st_dev, after.st_ino, after.st_size, after.st_mtime_ns, after.st_ctime_ns)
                 and path.resolve(strict=True) == target, "Input changed during hashing")
            need(key not in result["files"] or result["files"][key] == digest, "Conflicting input bytes")
            if key not in result["files"]:
                result["bytes_hashed"] += actual.st_size
            result["files"][key] = digest
    for path, source_tree in roots:
        visit(path, set(), source_tree)
    for path in files:
        need(Path(path).is_file(), "Required input missing: " + str(path))
        visit(path, set())
    result["files_checked"] = len(result["files"])
    result["routes_checked"] = len(result["routes"])
    result["guard_pass"] = True
    result["execution"] = {"same_driver_process": self_identity(), "Source": ref(Path(__file__).resolve()),
                           "UTC_start": started, "UTC_end": utc(), "monotonic_elapsed_seconds": time.monotonic() - tick,
                           "separate_native_child_or_wait_claimed": False}
    return result


def actual_process(argv, cwd, env, job):
    job.mkdir(parents=True, exist_ok=False)
    save(job / "JOB_SPEC.json", {"schema": "FRESH_LAKE772_NATIVE_JOB_SPEC_V1", "argv": argv,
         "cwd": str(cwd), "environment_overrides": {k: env[k] for k in
         ("PATH", "LEAN_NUM_THREADS", "TMPDIR", "TMP", "TEMP", "XDG_CACHE_HOME", "PYTHONDONTWRITEBYTECODE")},
         "cleared_environment_names": ["LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LEAN_PLUGIN_PATH"],
         "strict_nested_compiler_concurrency_or_memory_cap_claimed": False})
    tick, started = time.monotonic(), utc()
    with (job / "stdout").open("xb") as out, (job / "stderr").open("xb") as err:
        proc = subprocess.Popen(argv, cwd=cwd, env=env, stdin=subprocess.DEVNULL,
                                stdout=out, stderr=err, start_new_session=True)
        identity = {"pid": proc.pid, "argv": argv, "start_ticks": None, "observed": False}
        try:
            fields = Path("/proc/%d/stat" % proc.pid).read_text().rsplit(")", 1)[1].split()
            identity.update({"start_ticks": int(fields[19]), "observed": True})
        except FileNotFoundError:
            pass
        save(job / "LINUX_PID.json", identity)
        waited, status, usage = os.wait4(proc.pid, 0)
        code = os.WEXITSTATUS(status) if os.WIFEXITED(status) else -os.WTERMSIG(status)
        proc.returncode = code
    elapsed = time.monotonic() - tick
    leaf = {"schema": "FRESH_LAKE772_NATIVE_RUSAGE_V1", "pid": proc.pid, "actual_exit": code,
            "natural_completion": code >= 0, "max_rss_KiB": usage.ru_maxrss,
            "user_seconds": usage.ru_utime, "system_seconds": usage.ru_stime,
            "monotonic_elapsed_seconds": elapsed,
            "scope": "One waited Lake parent with Linux wait4 accounting; not772 compiler PIDs or simultaneous RSS sum"}
    save(job / "LEAF_RUSAGE.json", leaf)
    wait = {"schema": "FRESH_LAKE772_ACTUAL_NATIVE_WAIT_V1", "argv": argv, "cwd": str(cwd),
            "actual_pid": proc.pid, "native_start_ticks": identity["start_ticks"],
            "actual_exit": code, "natural_wait": True, "natural_completion": code >= 0,
            "UTC_start": started, "UTC_end": utc(), "monotonic_elapsed_seconds": elapsed,
            "waited_pid": waited, "resource_stop_sent_by_this_driver": False,
            "stdout": ref(job / "stdout"), "stderr": ref(job / "stderr"),
            "JOB_SPEC": ref(job / "JOB_SPEC.json"), "LINUX_PID": ref(job / "LINUX_PID.json"),
            "LEAF_RUSAGE": ref(job / "LEAF_RUSAGE.json")}
    save(job / "ACTUAL_WAIT.json", wait)
    return ref(job / "ACTUAL_WAIT.json"), wait


def dependency_authority(repo, runtime, source_manifest, lock, receipt_path):
    receipt = read(receipt_path)
    need(receipt["schema"] == "PUBLIC_PINNED_DEPENDENCY_PREPARATION_RESULT_V2" and receipt["stage"] == "build",
         "Need actual v5 dependency-build receipt")
    for flag in ("needed_dependency_closure_build_pass", "all185_explicit_PROJECT_external_boundaries_built", "input_pins_unchanged", "no_public_binary_cache_requested"):
        need(receipt[flag] is True, "Dependency build gate missing: " + flag)
    need(receipt["validation_error"] is None and receipt["PROJECT_objects_built_or_copied"] is False, "Dependency build failed or copied PROJECT")
    need(Path(receipt["repository"]).resolve() == repo and
         receipt["preparation_Source_sha256"] == sha(repo / "scripts/prepare_dependencies_v5.py") and
         receipt["source_manifest_sha256"] == sha(repo / "SOURCE_MANIFEST.json") and
         receipt["dependency_lock_sha256"] == sha(repo / "dependency-lock.json"), "Dependency producer selection differs")
    need(receipt["actual_Lake_path"] == str(runtime / "bin/lake") and
         receipt["actual_Lean_sha256"] == lock["lean"]["compiler_sha256"]["linux"], "Dependency runtime differs")
    expected = sorted({m for row in source_manifest["source_records"] for m in row["external_imports"]})
    need(len(expected) == 185, "Wrong185 boundary")
    targets, files, heads, remotes = [], [receipt_path], {}, {}
    for item in receipt["actual_waits"]:
        path = Path(item["path"]).resolve(strict=True)
        need(below(path, repo) and sha(path) == item["sha256"], "Dependency actual wait changed")
        wait = read(path)
        need(wait["actual_exit"] == 0 and wait["natural_wait"] is True and wait["signals_sent"] is False and
             wait["actual_pid"] == item["actual_pid"] and wait["argv"] == item["argv"], "Dependency actual subprocess not zero")
        files.append(path)
        for stream in ("stdout", "stderr"):
            actual = path.parent / stream
            need(sha(actual) == wait[stream + "_sha256"], "Dependency native stream changed")
            files.append(actual)
        argv = wait["argv"]
        if "-C" in argv:
            package_route = str(Path(argv[argv.index("-C") + 1]).resolve())
            text = (path.parent / "stdout").read_text(encoding="utf-8").strip()
            if argv[-2:] == ["rev-parse", "HEAD"]:
                heads.setdefault(package_route, []).append(text)
            if argv[-3:] == ["remote", "get-url", "origin"]:
                remotes.setdefault(package_route, []).append(text)
        if len(argv) == 5 and argv[1:4] == ["--no-cache", "--rehash", "build"]:
            need(argv[0] == str(runtime / "bin/lake"), "Dependency Lake changed")
            targets.append(argv[4])
    need(targets == ["+" + m + ":olean" for m in expected], "Not all185 actual targets")
    identities = []
    for package in lock["packages"]:
        route = repo / lock["packages_directory"] / package["name"]
        key = str(route.resolve(strict=True))
        need(heads.get(key) == [package["rev"], package["rev"]] and
             remotes.get(key) == [package["url"], package["url"]], "Missing exact pre/post package HEAD/remote observations")
        identities.append({"name": package["name"], "url": package["url"], "rev": package["rev"],
                           "root": key, "config": ref(route / package["configFile"]),
                           "genuine_pre_and_post185_HEAD_remote_waits_verified": True})
    before_path, after_path = receipt_path.parent / "BEFORE_INPUT_GUARDS.json", receipt_path.parent / "AFTER_INPUT_GUARDS.json"
    before, after = read(before_path), read(after_path)
    need(before["all_exact"] is True and after["all_unchanged"] is True and after["changed"] == [], "Dependency byte guards failed")
    for path, digest in before["files"].items():
        path = Path(path).resolve(strict=True)
        need(below(path, repo) or below(path, runtime), "Dependency input outside selected repo/runtime")
        need(sha(path) == digest, "A genuine dependency input changed")
        files.append(path)
    files += [before_path, after_path]
    return files, identities


def absence_table(modules, roots):
    rows = []
    for root in roots:
        for module in modules:
            ordinary = root / (module.replace(".", "/") + ".olean")
            for path in (ordinary, Path(str(ordinary) + ".server"), Path(str(ordinary) + ".private")):
                need(not os.path.lexists(path), "Existing PROJECT artifact: " + str(path))
            rows.append({"module": module, "root": str(root), "ordinary_and_all_tiers_absent": True})
    return {"schema": "FRESH_LAKE772_ALL_SEARCH_ROOT_TARGET_ABSENCE_V1", "rows": rows,
            "modules": len(modules), "roots": [str(p) for p in roots], "checks": len(rows), "all_absent": True}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--repository", type=Path, required=True)
    parser.add_argument("--runtime", type=Path, required=True)
    parser.add_argument("--dependency-build", type=Path, required=True)
    parser.add_argument("--producer-packet", type=Path, required=True)
    parser.add_argument("--reviewed-producer-packet-sha256", required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--quiescent-dependencies", action="store_true")
    parser.add_argument("--authorized-full-local-build", action="store_true")
    args = parser.parse_args()
    need(sys.platform.startswith("linux"), "Native Linux Python required")
    need(args.authorized_full_local_build and args.quiescent_dependencies, "Root authorization and frozen dependency inputs required")
    repo, runtime = args.repository.resolve(strict=True), args.runtime.resolve(strict=True)
    packet_path = args.producer_packet.resolve(strict=True)
    need(sha(packet_path) == args.reviewed_producer_packet_sha256, "Wrong reviewed producer packet")
    packet = read(packet_path)
    for name, expected in packet["file_pins"].items():
        need(sha(packet_path.parent / name) == expected["sha256"], "Producer payload changed")
    for name, expected in packet["repository_pins"].items():
        need(sha(repo / name) == expected["sha256"], "Frozen repository selection changed: " + name)
    need(sha(Path(__file__).resolve()) == packet["file_pins"][Path(__file__).name]["sha256"], "Executed another producer Source")
    manifest, lock = read(repo / "SOURCE_MANIFEST.json"), read(repo / "dependency-lock.json")
    records = manifest["source_records"]
    modules = [row["module"] for row in records]
    need(len(modules) == len(set(modules)) == 772 and set(modules) == set(manifest["topological_order"]), "Not exact772 Source")
    source_set = {str(p.relative_to(repo)).replace("\\", "/") for p in (repo / "src").rglob("*.lean")}
    need(source_set == {row["relative_source"] for row in records}, "Extra/missing Source")
    for row in records:
        need(below(repo / row["relative_source"], repo / "src") and sha(repo / row["relative_source"]) == row["sha256"], "Current mathematical Source changed")
    lakefile = (repo / "lakefile.lean").read_text(encoding="utf-8")
    globs = re.findall(r"\.one `([A-Za-z_][A-Za-z0-9_.]*)", lakefile)
    need('moreLeanArgs := #["--trust=0", "-DmaxHeartbeats=4000000"]' in lakefile and
         len(globs) == len(set(globs)) == 772 and set(globs) == set(modules), "Full frozen Lake target/trust0 differs")
    need(sha(runtime / "bin/lean") == lock["lean"]["compiler_sha256"]["linux"], "Wrong official Linux Lean")
    need(len(lock["packages"]) == 9 and len({p["name"] for p in lock["packages"]}) == 9, "Need all9 packages")
    packages = [(repo / lock["packages_directory"] / p["name"]).resolve(strict=True) for p in lock["packages"]]
    public = [p / ".lake/build/lib/lean" for p in packages]
    project = repo / ".lake/build/lib/lean"
    package_by_name = {entry["name"]: path for entry, path in zip(lock["packages"], packages)}
    for patch in lock["patches"]:
        need(sha(repo / patch["release_source"]) == sha(package_by_name[patch["package"]] / patch["relative_source"]) == patch["sha256"], "Exact dependency variant changed")
    dependency = args.dependency_build.resolve(strict=True)
    inherited, identities = dependency_authority(repo, runtime, manifest, lock, dependency)
    output = args.output.resolve()
    need(below(output, repo / "verification_results") and output != repo / "verification_results" and not output.exists(), "Select fresh verification_results output")
    output.mkdir(parents=True, exist_ok=False)
    (output / "tmp").mkdir(); (output / "cache").mkdir(); (output / "config").mkdir()
    env = dict(os.environ)
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LEAN_PLUGIN_PATH"):
        env.pop(key, None)
    env.update({"PATH": str(runtime / "bin") + os.pathsep + env.get("PATH", ""), "LEAN_NUM_THREADS": "1",
                "TMPDIR": str(output / "tmp"), "TMP": str(output / "tmp"), "TEMP": str(output / "tmp"),
                "XDG_CACHE_HOME": str(output / "cache"), "XDG_CONFIG_HOME": str(output / "config"),
                "PYTHONDONTWRITEBYTECODE": "1", "GIT_TERMINAL_PROMPT": "0"})
    summary = {"schema": "FRESH_PUBLIC772_LAKE_PROJECT_BUILD_RESULT_V1", "UTC_start": utc(),
               "repository_root": str(repo), "runtime_root": str(runtime), "project_object_root": str(project),
               "Source_manifest": ref(repo / "SOURCE_MANIFEST.json"), "dependency_lock": ref(repo / "dependency-lock.json"),
               "producer_Source_packet": ref(packet_path), "producer_Source": ref(Path(__file__).resolve()),
               "dependency_build": ref(dependency), "package_roots": [str(p) for p in packages],
               "qualified_dependency_identities": identities, "actual_driver_process": self_identity(),
               "public_roots": [str(p) for p in public], "expected_modules": 772, "module_outputs": [],
               "actual_Lake_wait": None, "lookup_environment_probe": None, "before": None, "after": None,
               "target_absence": None, "all772_fresh_Lake_build_pass": False, "input_guards_unchanged": False,
               "validation_error": None, "per_module_native_child_waits_claimed": False,
               "historical_PROJECT_objects_copied_or_reused": False, "official_Lake_full_library_target": "FractalSaturation",
               "frozen_lakefile_moreLeanArgs_trust0_verified": True, "LEAN_NUM_THREADS_requested": 1,
               "strict_nested_compiler_concurrency_or_memory_cap_claimed": False, "strict_whole_article_acceptance": False}
    tick, before = time.monotonic(), None
    roots = [(repo / "src", False), (runtime / "bin", False), (runtime / "lib", False)]
    roots += [(p, True) for p in packages] + [(p, False) for p in public]
    roots += [(p / ".lake", "configuration") for p in [repo] + packages]
    files = inherited + [packet_path, Path(__file__).resolve()] + [packet_path.parent / n for n in packet["file_pins"]]
    files += [repo / n for n in packet["repository_pins"]]
    allowed = [repo, runtime, packet_path.parent]
    try:
        absence_table(modules, [project] + public + [runtime / "lib/lean"])
        code = "import os,json;print(json.dumps({k:os.environ.get(k)for k in ['LEAN_PATH','LEAN_SYSROOT','LEAN_SRC_PATH','LEAN_PLUGIN_PATH']}))"
        probe_ref, probe_wait = actual_process([str(runtime / "bin/lake"), "env", "/usr/bin/python3", "-B", "-c", code], repo, env, output / "lookup_probe")
        summary["lookup_environment_probe"] = probe_ref
        need(probe_wait["actual_exit"] == 0 and probe_wait["native_start_ticks"], "Actual Lake environment probe failed")
        probe = json.loads((output / "lookup_probe/stdout").read_text(encoding="utf-8").splitlines()[-1])
        lookup = [(Path(p) if Path(p).is_absolute() else repo / p).resolve() for p in (probe["LEAN_PATH"] or "").split(os.pathsep) if p]
        need(lookup and len(lookup) == len(set(lookup)) and all(p in [project] + public + [runtime / "lib/lean"] for p in lookup), "Unexpected actual Lake LEAN_PATH route")
        need(project in lookup and all(p in lookup for p in public), "Actual Lake environment omitted a package/project root")
        summary["actual_Lake_environment"] = probe
        summary["actual_lookup_roots"] = [str(p) for p in lookup] + ([str(runtime / "lib/lean")] if runtime / "lib/lean" not in lookup else [])
        absence = absence_table(modules, [project] + public + [runtime / "lib/lean"])
        save(output / "TARGET_ABSENCE.json", absence); summary["target_absence"] = ref(output / "TARGET_ABSENCE.json")
        files += [output / "TARGET_ABSENCE.json", output / "lookup_probe/ACTUAL_WAIT.json", output / "lookup_probe/JOB_SPEC.json", output / "lookup_probe/LINUX_PID.json", output / "lookup_probe/LEAF_RUSAGE.json", output / "lookup_probe/stdout", output / "lookup_probe/stderr"]
        before = input_guard(roots, files, allowed)
        save(output / "BEFORE_INPUT_GUARDS.json", before); summary["before"] = ref(output / "BEFORE_INPUT_GUARDS.json")
        wait_ref, wait = actual_process([str(runtime / "bin/lake"), "--no-cache", "--rehash", "build", "FractalSaturation"], repo, env, output / "job_lake")
        summary["actual_Lake_wait"] = wait_ref
        need(wait["actual_exit"] == 0 and wait["native_start_ticks"], "Full official Lake target failed")
        for stream in ("stdout", "stderr"):
            text = (output / "job_lake" / stream).read_text(encoding="utf-8", errors="strict")
            need("declaration uses 'sorry'" not in text and "declaration uses `sorry`" not in text, "Compiler reported admitted proof")
        outputs = {str(p.relative_to(project)).replace("\\", "/") for p in project.rglob("*.olean")}
        need(outputs == {m.replace(".", "/") + ".olean" for m in modules}, "Actual complete772 output module set differs")
        for row in records:
            obj = project / (row["module"].replace(".", "/") + ".olean")
            need(obj.is_file() and not obj.is_symlink() and sha(repo / row["relative_source"]) == row["sha256"], "Object missing or Source changed")
            summary["module_outputs"].append({"module": row["module"], "relative_source": row["relative_source"],
                    "Source_sha256": row["sha256"], "object_path": str(obj), "object_sha256": sha(obj)})
    except Exception as error:
        summary["validation_error"] = type(error).__name__ + ": " + str(error)
    try:
        after = input_guard(roots, files, allowed)
        save(output / "AFTER_INPUT_GUARDS.json", after); summary["after"] = ref(output / "AFTER_INPUT_GUARDS.json")
        summary["input_guards_unchanged"] = before is not None and before["files"] == after["files"] and before["routes"] == after["routes"]
    except Exception as error:
        summary["after_guard_error"] = type(error).__name__ + ": " + str(error)
    summary["all772_fresh_Lake_build_pass"] = summary["validation_error"] is None and len(summary["module_outputs"]) == 772 and summary["input_guards_unchanged"] is True
    summary["UTC_end"], summary["monotonic_elapsed_seconds"] = utc(), time.monotonic() - tick
    save(output / "BUILD_RESULT.json", summary)
    print(json.dumps({k: v for k, v in summary.items() if k != "module_outputs"}), flush=True)
    return 0 if summary["all772_fresh_Lake_build_pass"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
