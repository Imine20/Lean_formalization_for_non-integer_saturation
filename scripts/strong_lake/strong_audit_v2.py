#!/usr/bin/env python3
"""Fresh serial strong audit with an honest complete-Lake producer adapter."""
import argparse
import datetime
import hashlib
import json
import os
from pathlib import Path
import resource
import signal
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
AUDIT = ROOT / "audit_tools"
STACK = 256 * 1024 * 1024
GIB = 1024 ** 3


def need(value, message):
    if not value:
        raise RuntimeError(message)


def read(path):
    p = Path(path)
    need(p.stat().st_size <= 512 * 1024 ** 2, "Oversized JSON: " + str(p))
    return json.loads(p.read_text(encoding="utf-8"))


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
    return value.hexdigest()


def ref(path):
    return {"path": str(Path(path).resolve()), "sha256": sha(path)}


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
    for root in roots:
        for path in sorted(Path(root).rglob("*")):
            if path.is_symlink() or (path.is_file() and path.name.endswith((".olean", ".olean.server", ".olean.private"))):
                st = path.lstat()
                result[str(path)] = [str(path.resolve(strict=True)), st.st_dev, st.st_ino,
                                     st.st_size, st.st_mtime_ns, path.is_symlink()]
    return result


def memory_available():
    data = Path("/proc/meminfo").read_text(encoding="ascii")
    return int(next(x.split()[1] for x in data.splitlines() if x.startswith("MemAvailable:"))) * 1024


def start_ticks(pid):
    data = Path("/proc/%d/stat" % pid).read_text(encoding="ascii")
    return int(data[data.rfind(")") + 2:].split()[19])


def run_child(label, argv, work, env, minimum_memory):
    """Actual wait4/rusage, owned PID, child-only 256MiB stack; never retries."""
    need(memory_available() >= minimum_memory, "Insufficient memory before " + label)
    work = Path(work)
    work.mkdir(parents=True, exist_ok=False)
    save(work / "JOB_SPEC.json", {"label": label, "argv": argv, "cwd": str(ROOT),
         "LEAN_PATH": env["LEAN_PATH"], "stack_soft_bytes_requested": STACK})
    def setup():
        soft, hard = resource.getrlimit(resource.RLIMIT_STACK)
        if hard != resource.RLIM_INFINITY and hard < STACK:
            raise RuntimeError("Child stack hard limit below256MiB")
        resource.setrlimit(resource.RLIMIT_STACK, (max(soft, STACK) if soft != resource.RLIM_INFINITY else soft, hard))
        os.setsid()
    began, began_utc = time.monotonic(), utc()
    stopped = False
    with (work / "stdout").open("xb") as stdout, (work / "stderr").open("xb") as stderr:
        proc = subprocess.Popen(argv, cwd=ROOT, env=env, stdin=subprocess.DEVNULL,
                                stdout=stdout, stderr=stderr, preexec_fn=setup)
        ticks = start_ticks(proc.pid)
        save(work / "LINUX_PID.json", {"pid": proc.pid, "start_ticks": ticks, "argv": argv})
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
                if not stopped and memory_available() < GIB:
                    need(start_ticks(proc.pid) == ticks, "Owned PID identity changed")
                    os.killpg(proc.pid, signal.SIGTERM)
                    stopped = True
                time.sleep(0.25)
        except BaseException as error:
            monitor_error = type(error).__name__ + ": " + str(error)
            if proc.returncode is None:
                need(start_ticks(proc.pid) == ticks, "Owned PID changed during cleanup")
                try:
                    os.killpg(proc.pid, signal.SIGTERM)
                except ProcessLookupError:
                    pass
                stopped = True
                _, status, usage = os.wait4(proc.pid, 0)
                code = os.WEXITSTATUS(status) if os.WIFEXITED(status) else -os.WTERMSIG(status)
                proc.returncode = code
    wait = {"schema": "PUBLIC_FRESH_NATIVE_ACTUAL_WAIT_V1", "label": label, "argv": argv,
            "pid": proc.pid, "start_ticks": ticks, "UTC_start": began_utc, "UTC_end": utc(),
            "monotonic_elapsed_seconds": time.monotonic() - began, "actual_exit": code,
            "natural_wait": True, "natural_completion": code >= 0, "resource_stop_sent": stopped,
            "actual_stack_limit_line": limit, "monitor_error": monitor_error, "max_rss_KiB": usage.ru_maxrss,
            "user_seconds": usage.ru_utime, "system_seconds": usage.ru_stime,
            "stdout_sha256": sha(work / "stdout"), "stderr_sha256": sha(work / "stderr")}
    save(work / "ACTUAL_WAIT.json", wait)
    need(code == 0 and not stopped and monitor_error is None, "Actual child failed: " + label + "; see " + str(work))
    return ref(work / "ACTUAL_WAIT.json")


def source_files():
    paths = list((ROOT / "src").rglob("*.lean")) + [p for p in AUDIT.rglob("*") if p.is_file()]
    paths += list((ROOT / "scripts").glob("*.py"))
    paths += [ROOT / n for n in ("lean-toolchain", "lakefile.lean", "lake-manifest.json", "SOURCE_MANIFEST.json", "dependency-lock.json") if (ROOT / n).is_file()]
    return sorted(paths)


def build_tools(output, runtime, project, public_roots, minimum_memory):
    obj, cdir, bindir = output / "tools/objects", output / "tools/c", output / "tools/bin"
    for path in (obj, cdir, bindir):
        path.mkdir(parents=True)
    roots = [obj, project, *public_roots, runtime / "lib/lean"]
    env = {k: v for k, v in os.environ.items() if not k.startswith("LEAN_") and k not in
           ("DYLD_LIBRARY_PATH", "LD_PRELOAD", "LD_LIBRARY_PATH", "CFLAGS", "CXXFLAGS", "LDFLAGS", "CPATH", "LIBRARY_PATH")}
    env["LEAN_PATH"] = os.pathsep.join(str(p) for p in roots)
    env["LD_LIBRARY_PATH"] = str(runtime / "lib/lean")
    env["PATH"] = str(runtime / "bin") + os.pathsep + env.get("PATH", "")
    helpers = ["RawOLeanReconciliation", "RawOLeanClosure", "OfficialReplayModuleBatches",
               "ReplayControlsAndAxioms753", "ProjectionReferenceV2", "ImportedRawReachableV2",
               "Std3Containment", "SingleEnvironmentRaw", "CanonicalCompleteWitness"]
    mains = ["SingleEnvironmentContext", "PortableOwnerKernel", "Operator30PartsProbe", "FullImportedBody"]
    waits = []
    for name in helpers + mains:
        argv = [str(runtime / "bin/lean"), "-j1", "--trust=0", "-M4096", "--root=" + str(AUDIT),
                "-o", str(obj / (name + ".olean")), "-c", str(cdir / (name + ".c")), str(AUDIT / (name + ".lean"))]
        waits.append(run_child("emit_" + name, argv, output / "tool_jobs" / ("emit_" + name), env, minimum_memory))
        waits.append(run_child("cc_" + name, [str(runtime / "bin/leanc"), "-O2", "-c", "-o", str(obj / (name + ".o")), str(cdir / (name + ".c"))], output / "tool_jobs" / ("cc_" + name), env, minimum_memory))
    for name in mains:
        argv = [str(runtime / "bin/leanc"), "-O2", "-o", str(bindir / name)] + [str(obj / (x + ".o")) for x in helpers + [name]]
        waits.append(run_child("link_" + name, argv, output / "tool_jobs" / ("link_" + name), env, minimum_memory))
    save(output / "AUDIT_TOOL_BUILD_RESULT.json", {"all_actual_steps_zero": True, "actual_waits": waits,
         "artifacts": pins(p for root in (obj, cdir, bindir) for p in root.iterdir())})
    return bindir, env, roots


def scope_probe(output, binaries, env, index_path, roots, contract, minimum_memory):
    job = output / "probe_job"
    wait = run_child("actual_complete_import_probe", [str(binaries / "Operator30PartsProbe"), str(AUDIT / "project-headers.json"), str(index_path)], job, env, minimum_memory)
    bases, parts = {}, {}
    for line in (job / "stdout").read_text(encoding="utf-8").splitlines():
        if line.startswith("ACTUAL_MODULE_BASE "):
            _, module, path = line.split(" ", 2)
            need(module not in bases, "Duplicate actual module probe")
            bases[module] = path
        elif line.startswith("ACTUAL_MODULE_PART "):
            _, module, path = line.split(" ", 2)
            parts.setdefault(module, []).append(path)
    need(set(bases) == set(parts) == set(contract["module_names"]), "Fresh actual import module set differs")
    modules, paths = [], []
    allowed = [str(p.resolve()) for p in roots]
    for module in contract["module_names"]:
        ordinary, actual = bases[module], parts[module]
        need(len(actual) in (1, 3) and len(set(actual)) == len(actual) and actual[0] == str(Path(ordinary).resolve()), "Not a complete official module/legacy part prefix")
        need(all(any(str(Path(p).resolve()).startswith(root + os.sep) for root in allowed) for p in actual), "Actual part outside qualified roots")
        expected = [str(Path(ordinary).resolve())] + ([str(Path(ordinary + ".server").resolve()), str(Path(ordinary + ".private").resolve())] if len(actual) == 3 else [])
        need(actual == expected, "Actual serialized part order differs")
        paths.extend(actual)
        modules.append({"module": module, "ordinary": ordinary, "parts": actual, "parts_sha256": [sha(p) for p in actual]})
    manifest = {"schema": "FRESH_GLOBAL_COMPLETE_LITERAL_W_MANIFEST_V1", "modules": modules,
                "module_count": len(modules), "part_count": len(paths), "allowed_roots": allowed}
    manifest["manifest_identity"] = hashlib.sha256(json.dumps(manifest, sort_keys=True, separators=(",", ":")).encode()).hexdigest()
    save(output / "canonical-W.json", manifest)
    save(output / "qualified-probe.json", {"ordinary_paths": bases, "module_parts": parts, "allowed_roots": allowed, "actual_probe_wait": wait})
    return manifest, paths, bases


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


def qualify_adapter_source(args):
    path = local_path(args.producer_adapter_source_packet).resolve(strict=True)
    need(sha(path) == args.reviewed_producer_adapter_packet_sha256,
         "Wrong reviewed Lake-adapter source packet")
    packet = read(path)
    need(packet["schema"] == "PUBLIC_FRESH_LAKE_STRONG_PRODUCER_ADAPTER_SOURCE_PACKET_V2",
         "Wrong adapter packet schema")
    need(packet["base_audit_source_packet_sha256"] == sha(AUDIT / "AUDIT_SOURCE_MANIFEST.json"),
         "Underlying full strong-audit source packet differs")
    need(packet["Lake_producer_Source_packet_sha256"] == args.reviewed_build_source_packet_sha256,
         "Lake producer is not the one reviewed for this adapter")
    inputs = [path, Path(__file__).resolve()]
    for relative, digest in packet["file_sha256"].items():
        candidate = (path.parent / relative).resolve(strict=True)
        need(str(candidate).startswith(str(path.parent) + os.sep), "Adapter source path escaped packet")
        need(sha(candidate) == digest, "Adapter source payload changed: " + relative)
        inputs.append(candidate)
    need(sha(Path(__file__).resolve()) == packet["file_sha256"]["strong_audit_v2.py"],
         "Executed adapter does not match reviewed source")
    return inputs


def verified_lake_wait(item, expected_argv, runtime):
    path, wait = verified_reference(item, "genuine Lake wait")
    need(wait["schema"] == "FRESH_LAKE772_ACTUAL_NATIVE_WAIT_V1"
         and wait["argv"] == expected_argv and local_path(wait["cwd"]).resolve() == ROOT,
         "Lake actual command/cwd differs")
    pid, ticks = wait["actual_pid"], wait["native_start_ticks"]
    need(type(pid) is int and pid > 0 and type(ticks) is int and ticks > 0
         and wait["waited_pid"] == pid and wait["actual_exit"] == 0
         and wait["natural_wait"] is True and wait["natural_completion"] is True
         and wait["resource_stop_sent_by_this_driver"] is False
         and wait["monotonic_elapsed_seconds"] >= 0, "Lake parent did not genuinely complete")
    inputs, parsed = [path], {}
    for name in ("JOB_SPEC", "LINUX_PID", "LEAF_RUSAGE", "stdout", "stderr"):
        p, value = verified_reference(wait[name], "Lake " + name, name not in ("stdout", "stderr"))
        need(p == path.parent / ({"JOB_SPEC": "JOB_SPEC.json", "LINUX_PID": "LINUX_PID.json",
             "LEAF_RUSAGE": "LEAF_RUSAGE.json"}.get(name, name)), "Lake job file relocated")
        inputs.append(p)
        parsed[name] = value
    spec, identity, usage = parsed["JOB_SPEC"], parsed["LINUX_PID"], parsed["LEAF_RUSAGE"]
    need(spec["schema"] == "FRESH_LAKE772_NATIVE_JOB_SPEC_V1" and spec["argv"] == expected_argv
         and local_path(spec["cwd"]).resolve() == ROOT and spec["environment_overrides"]["LEAN_NUM_THREADS"] == "1"
         and spec["environment_overrides"]["PATH"].split(os.pathsep)[0] == str(runtime / "bin")
         and spec["cleared_environment_names"] == ["LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LEAN_PLUGIN_PATH"]
         and spec["strict_nested_compiler_concurrency_or_memory_cap_claimed"] is False,
         "Lake actual job/environment differs")
    need(identity["observed"] is True and identity["pid"] == pid and identity["start_ticks"] == ticks
         and identity["argv"] == expected_argv and usage["schema"] == "FRESH_LAKE772_NATIVE_RUSAGE_V1"
         and usage["pid"] == pid and usage["actual_exit"] == 0 and usage["natural_completion"] is True
         and usage["monotonic_elapsed_seconds"] == wait["monotonic_elapsed_seconds"]
         and usage["max_rss_KiB"] >= 0, "Lake actual PID/wait4/rusage differs")
    return path, wait, inputs


def qualify_lake_producer(args, build, result_path, runtime, public_roots, source_by_module):
    need(build["schema"] == "FRESH_PUBLIC772_LAKE_PROJECT_BUILD_RESULT_V1"
         and build["all772_fresh_Lake_build_pass"] is True and build["expected_modules"] == 772
         and build["input_guards_unchanged"] is True and build["validation_error"] is None
         and build["historical_PROJECT_objects_copied_or_reused"] is False
         and build["per_module_native_child_waits_claimed"] is False
         and build["frozen_lakefile_moreLeanArgs_trust0_verified"] is True
         and build["official_Lake_full_library_target"] == "FractalSaturation"
         and build["LEAN_NUM_THREADS_requested"] == 1
         and build["strict_nested_compiler_concurrency_or_memory_cap_claimed"] is False
         and build["strict_whole_article_acceptance"] is False,
         "Not a complete honest fresh trust-zero Lake build")
    project = local_path(build["project_object_root"]).resolve(strict=True)
    need(local_path(build["repository_root"]).resolve() == ROOT
         and local_path(build["runtime_root"]).resolve() == runtime
         and project == (ROOT / ".lake/build/lib/lean").resolve() and project not in public_roots,
         "Actual build/repository/runtime roots differ")
    inputs = [result_path]
    for field, expected in (("Source_manifest", ROOT / "SOURCE_MANIFEST.json"),
                            ("dependency_lock", ROOT / "dependency-lock.json")):
        path, _ = verified_reference(build[field], field)
        need(path == expected.resolve(), "Build used another " + field)
        inputs.append(path)
    packet_path = local_path(args.build_source_packet).resolve(strict=True)
    need(sha(packet_path) == args.reviewed_build_source_packet_sha256, "Wrong reviewed Lake producer packet")
    selected_packet, producer_packet = verified_reference(build["producer_Source_packet"], "Lake producer packet")
    need(selected_packet == packet_path and producer_packet["schema"] ==
         "FROZEN_PRIVATE_FRESH_PUBLIC772_SINGLE_LAKE_PRODUCER_SOURCE_PACKET_V1", "Actual Lake producer selection differs")
    inputs.append(packet_path)
    for directory, table in ((packet_path.parent, producer_packet["file_pins"]),
                             (ROOT, producer_packet["repository_pins"])):
        for relative, pin in table.items():
            path = (directory / relative).resolve(strict=True)
            need(str(path).startswith(str(directory) + os.sep) and sha(path) == pin["sha256"],
                 "Reviewed Lake producer/repository Source changed: " + relative)
            inputs.append(path)
    producer, _ = verified_reference(build["producer_Source"], "actual executed Lake producer", False)
    need(producer == (packet_path.parent / "build_public_lake.py").resolve()
         and sha(producer) == producer_packet["file_pins"]["build_public_lake.py"]["sha256"],
         "Actual executed producer differs")
    lock = read(ROOT / "dependency-lock.json")
    need(sha(runtime / "bin/lean") == lock["lean"]["compiler_sha256"]["linux"], "Pinned official compiler differs")
    packages = [(ROOT / lock["packages_directory"] / p["name"]).resolve(strict=True) for p in lock["packages"]]
    expected_public = [p / ".lake/build/lib/lean" for p in packages]
    need(len(packages) == len(set(packages)) == 9
         and [local_path(p).resolve() for p in build["package_roots"]] == packages
         and [local_path(p).resolve() for p in build["public_roots"]] == expected_public,
         "Nine locked dependency roots differ")
    identities = build["qualified_dependency_identities"]
    need(len(identities) == 9, "Nine genuine dependency identities required")
    for identity, package, path in zip(identities, lock["packages"], packages):
        need(all(identity[k] == package[k] for k in ("name", "url", "rev"))
             and local_path(identity["root"]).resolve() == path
             and identity["genuine_pre_and_post185_HEAD_remote_waits_verified"] is True,
             "Dependency pre/post checkout identity differs")
        config, _ = verified_reference(identity["config"], "dependency configuration", False)
        need(config == (path / package["configFile"]).resolve(), "Dependency configuration route differs")
        inputs.append(config)
    dependency_path, dependency = verified_reference(build["dependency_build"], "genuine v5 dependency build")
    need(dependency["schema"] == "PUBLIC_PINNED_DEPENDENCY_PREPARATION_RESULT_V2" and dependency["stage"] == "build"
         and dependency["validation_error"] is None and dependency["PROJECT_objects_built_or_copied"] is False
         and all(dependency[k] is True for k in ("needed_dependency_closure_build_pass",
             "all185_explicit_PROJECT_external_boundaries_built", "input_pins_unchanged", "no_public_binary_cache_requested"))
         and local_path(dependency["repository"]).resolve() == ROOT
         and dependency["preparation_Source_sha256"] == sha(ROOT / "scripts/prepare_dependencies_v5.py")
         and dependency["source_manifest_sha256"] == sha(ROOT / "SOURCE_MANIFEST.json")
         and dependency["dependency_lock_sha256"] == sha(ROOT / "dependency-lock.json")
         and dependency["actual_Lake_path"] == str(runtime / "bin/lake")
         and dependency["actual_Lean_sha256"] == lock["lean"]["compiler_sha256"]["linux"],
         "Fresh dependency boundary qualification differs")
    inputs.append(dependency_path)
    library_argv = [str(runtime / "bin/lake"), "--no-cache", "--rehash", "build", "FractalSaturation"]
    lake_path, lake_wait, lake_files = verified_lake_wait(build["actual_Lake_wait"], library_argv, runtime)
    code = "import os,json;print(json.dumps({k:os.environ.get(k)for k in ['LEAN_PATH','LEAN_SYSROOT','LEAN_SRC_PATH','LEAN_PLUGIN_PATH']}))"
    probe_argv = [str(runtime / "bin/lake"), "env", "/usr/bin/python3", "-B", "-c", code]
    probe_path, probe_wait, probe_files = verified_lake_wait(build["lookup_environment_probe"], probe_argv, runtime)
    need(lake_path == result_path.parent / "job_lake/ACTUAL_WAIT.json"
         and probe_path == result_path.parent / "lookup_probe/ACTUAL_WAIT.json"
         and (lake_wait["actual_pid"], lake_wait["native_start_ticks"]) !=
         (probe_wait["actual_pid"], probe_wait["native_start_ticks"]), "Metadata probe was confused with full-library build")
    inputs += lake_files + probe_files
    for stream in ("stdout", "stderr"):
        text = (lake_path.parent / stream).read_text(encoding="utf-8", errors="strict")
        need("declaration uses 'sorry'" not in text and "declaration uses `sorry`" not in text,
             "Lake reported an admitted proof")
    actual_env = json.loads((probe_path.parent / "stdout").read_text(encoding="utf-8").splitlines()[-1])
    need(actual_env == build["actual_Lake_environment"], "Actual Lake environment record differs from genuine probe")
    lookup = [(local_path(p) if Path(p).is_absolute() else ROOT / p).resolve()
              for p in (actual_env["LEAN_PATH"] or "").split(os.pathsep) if p]
    runtime_lib = runtime / "lib/lean"
    need(lookup and len(lookup) == len(set(lookup)) and project in lookup
         and set(expected_public) <= set(lookup) and set(lookup) <= {project, runtime_lib, *expected_public},
         "Unqualified actual Lake search root")
    if runtime_lib not in lookup:
        lookup.append(runtime_lib)
    need([local_path(p).resolve() for p in build["actual_lookup_roots"]] == lookup
         and lookup[-1] == runtime_lib
         and public_roots == [p for p in lookup if p not in (project, runtime_lib)],
         "Auditor must preserve actual PUBLIC lookup order and runtime fallback")
    absence_path, absence = verified_reference(build["target_absence"], "historical all-tier target absence")
    absence_roots = [project] + expected_public + [runtime_lib]
    need(absence["schema"] == "FRESH_LAKE772_ALL_SEARCH_ROOT_TARGET_ABSENCE_V1"
         and absence["all_absent"] is True and absence["modules"] == 772
         and absence["checks"] == len(absence["rows"]) == 8492
         and [local_path(p).resolve() for p in absence["roots"]] == absence_roots,
         "Incomplete genuine pre-build target absence")
    absence_pairs = [(r["module"], str(local_path(r["root"]).resolve())) for r in absence["rows"]]
    need(len(set(absence_pairs)) == 8492
         and set(absence_pairs) == {(m, str(p)) for p in absence_roots for m in source_by_module}
         and all(r["ordinary_and_all_tiers_absent"] is True for r in absence["rows"]),
         "Missing/duplicated PROJECT absence row or serialized tier")
    inputs.append(absence_path)
    before_path, before = verified_reference(build["before"], "Lake before-input guard")
    after_path, after = verified_reference(build["after"], "Lake after-input guard")
    need(before_path == result_path.parent / "BEFORE_INPUT_GUARDS.json"
         and after_path == result_path.parent / "AFTER_INPUT_GUARDS.json"
         and before["files"] == after["files"] and before["routes"] == after["routes"],
         "Actual complete Lake build guards disagree")
    driver = build["actual_driver_process"]
    need(type(driver["pid"]) is int and driver["pid"] > 0 and type(driver["start_ticks"]) is int
         and driver["start_ticks"] > 0 and isinstance(driver["argv"], list) and driver["argv"]
         and all(isinstance(x, str) for x in driver["argv"])
         and Path(driver["argv"][0]).name == producer.name,
         "Lake producer process/source identity absent")
    for guard in (before, after):
        execution = guard["execution"]
        need(guard["schema"] == "FRESH_LAKE772_COMPLETE_BYTE_ROUTE_GUARD_V1" and guard["guard_pass"] is True
             and guard["files_checked"] == len(guard["files"]) and guard["routes_checked"] == len(guard["routes"])
             and execution["same_driver_process"] == driver and execution["Source"] == build["producer_Source"]
             and execution["separate_native_child_or_wait_claimed"] is False
             and execution["monotonic_elapsed_seconds"] >= 0,
             "Genuine same-driver guard execution is missing or misrepresented")
    need(all(before["files"].get(str(p)) == sha(p) for p in inputs if p not in lake_files and p != result_path),
         "Producer BEFORE omitted an admitted source/probe/absence/dependency input")
    inherited = {}
    for p, digest in before["files"].items():
        canonical = str(local_path(p).resolve(strict=True))
        need(canonical not in inherited or inherited[canonical] == digest, "Conflicting build input alias")
        inherited[canonical] = digest
    for p, route in after["routes"].items():
        current = local_path(p)
        need(os.path.lexists(current) is route["exists"], "A qualified build route was added/removed")
        if route["exists"]:
            need(str(current.resolve(strict=True)) == route["resolved"] and current.is_symlink() is route["symlink"]
                 and (os.readlink(current) if current.is_symlink() else None) == route["link"]
                 and ("directory" if current.is_dir() else "file") == route["kind"], "A qualified build route changed")
    rows = build["module_outputs"]
    need(len(rows) == 772 and len({r["module"] for r in rows}) == 772
         and {r["module"] for r in rows} == set(source_by_module), "Not exact772 fresh Lake outputs")
    for row in rows:
        module = row["module"]
        source = source_by_module[module]
        obj = local_path(row["object_path"])
        expected = project / (module.replace(".", "/") + ".olean")
        need(row["relative_source"] == source["relative_source"] and row["Source_sha256"] == source["sha256"]
             and obj == expected and obj.is_file() and not obj.is_symlink() and sha(obj) == row["object_sha256"],
             "Fresh exact Source/object identity differs")
        need(not any(k in row for k in ("native_pid", "native_exit", "actual_wait", "native_start_ticks")),
             "Fabricated per-module native wait/identity claim")
        canonical = str(obj.resolve(strict=True))
        need(canonical not in inherited or inherited[canonical] == row["object_sha256"],
             "Conflicting fresh project object binding")
        inherited[canonical] = row["object_sha256"]
    need({str(p.relative_to(project)) for p in project.rglob("*.olean")} ==
         {m.replace(".", "/") + ".olean" for m in source_by_module}, "Extra/missing Lake project object")
    inputs += [before_path, after_path]
    return project, inputs, inherited


def perform(args):
    need(os.name == "posix" and Path("/proc/self/stat").is_file(), "Use Linux Python, including WSL")
    need(args.quiescent_inputs, "--quiescent-inputs must attest no other writer to source/build/dependency roots")
    out = local_path(args.output).resolve()
    need(not out.exists(), "Use a completely fresh strong-audit output directory")
    runtime = local_path(args.runtime).resolve(strict=True)
    public_roots = [local_path(p).resolve() for p in args.public_root]
    need(public_roots and len(set(public_roots)) == len(public_roots), "Need distinct PUBLIC object roots")
    packet_path = AUDIT / "AUDIT_SOURCE_MANIFEST.json"
    need(sha(packet_path) == args.reviewed_audit_packet_sha256, "Wrong reviewed portable auditor packet")
    packet = read(packet_path)
    for name, digest in packet["file_sha256"].items():
        path = (ROOT / name).resolve(strict=True)
        need(path.is_relative_to(ROOT) if hasattr(path, "is_relative_to") else str(path).startswith(str(ROOT) + os.sep), "Audit packet path escaped repository")
        need(sha(path) == digest, "Reviewed auditor Source changed: " + name)
    adapter_inputs = qualify_adapter_source(args)
    result_path = local_path(args.build_result).resolve(strict=True)
    build = read(result_path)
    contract = read(AUDIT / "scope-contract.json")
    manifest_source = read(ROOT / "SOURCE_MANIFEST.json")
    records = manifest_source["source_records"]
    need(len(records) == 772 and len({r["module"] for r in records}) == 772, "Source manifest is not exact772")
    source_by_module = {r["module"]: r for r in records}
    for row in records:
        need(sha(ROOT / row["relative_source"]) == row["sha256"] == contract["project_source_sha256"][row["module"]], "Frozen public mathematical Source changed")
    project, build_evidence, inherited_inputs = qualify_lake_producer(
        args, build, result_path, runtime, public_roots, source_by_module)
    build_packet_path = local_path(args.build_source_packet).resolve(strict=True)
    out.mkdir(parents=True)
    original_sources = pins(source_files() + adapter_inputs)
    binaries, env, search_roots = build_tools(out, runtime, project, public_roots, args.minimum_memory_gib * GIB)
    need(not unchanged(original_sources), "Source changed during audit-tool build")
    index_path = out / "project-index.json"
    save(index_path, {"source_records": records, "topological_order": manifest_source["topological_order"]})
    W, object_paths, bases = scope_probe(out, binaries, env, index_path, search_roots, contract, args.minimum_memory_gib * GIB)
    proof_inputs = list(original_sources) + list(inherited_inputs) + object_paths + build_evidence + [result_path, build_packet_path, result_path.parent / "BEFORE_INPUT_GUARDS.json", result_path.parent / "AFTER_INPUT_GUARDS.json", index_path, out / "canonical-W.json", out / "qualified-probe.json", out / "AUDIT_TOOL_BUILD_RESULT.json"]
    proof_inputs += [p for p in (out / "tools").rglob("*") if p.is_file()]
    initial, epoch = pins(proof_inputs), namespace(search_roots)
    need(all(initial.get(p) == h for p, h in inherited_inputs.items()), "A source/PUBLIC/compiler/runtime input changed after the genuine fresh build")
    save(out / "BEFORE_INPUT_GUARDS.json", {"all_exact": True, "files": initial, "namespace": epoch})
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
                  "actual_source_headers": str(AUDIT / "project-headers.json"),
                  "canonical_witness_manifest": str(out / "canonical-W.json"), "canonical_manifest_sha256": W["manifest_identity"],
                  "reference_result": str(rfile), "global_selected_external_roots": [{"name": r["name"], "owner": r["actual_owner"]} for r in contract["selected_borrowed_roots"]]}
        save(work / "CONFIG.json", config)
        save(work / "REGISTRY.json", {"qualified_Std3_containment_actual_reference_control": True, "certificates": certs})
        small = pins([work / "CONFIG.json", work / "REGISTRY.json", out / "qualified-probe.json", out / "canonical-W.json", binaries / "SingleEnvironmentContext"])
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
    borrowed = {inverse[r["name"]] for r in contract["selected_borrowed_roots"]}
    semantic = union - borrowed
    need(len(checked_modules) == 772 and len(union) == 13345 and occurrence_count == 13379 and duplicate_count == 34, "Whole772 conservation failed")
    need(len(semantic) == 13342 and len(borrowed) == 3 and semantic <= submitted <= union, "PROJECT root lacks genuine independent replay")
    extra = submitted - semantic
    need(extra == {inverse["ContinuousLinearMap.ring.congr_simp"]} and len(submitted) == 13343 and inverse["ContinuousLinearMap.ring.congr_simp"] in views["project_batch_010"]["owned"], "Actual replay/canonical origin partition changed")
    owner_by_module = {r["module"]: r["id"] for r in contract["public_owners"]}
    for row in contract["selected_borrowed_roots"]:
        need(inverse[row["name"]] in owner_views[owner_by_module[row["actual_owner"]]]["owned"], "PUBLIC root lacks prescribed genuine owner proof")
    finish_body_and_guards(args, out, runtime, public_roots, project, binaries, env, search_roots,
                           index_path, W, bases, contract, certs, display, extra, evidence, initial, epoch, result_path)


def finish_body_and_guards(args, out, runtime, public_roots, project, binaries, env, search_roots,
                           index_path, W, bases, contract, certs, display, extra, evidence, initial, epoch, result_path):
    body = out / "body"
    body.mkdir()
    headers = read(AUDIT / "project-headers.json")
    scope = {"project_modules": [r["module"] for r in headers], "imported_modules": contract["module_names"],
             "raw_names": sorted(display.values()), "expected_raw_occurrences": 13379,
             "expected_raw_exact_duplicates": 34, "expected_external_unique_roots": 3,
             "expected_complete_parts": W["part_count"]}
    save(body / "scope.json", scope)
    bw = run_child("primary_full772_imported_body", [str(binaries / "FullImportedBody"), str(project), str(AUDIT / "project-headers.json"), str(body / "scope.json"), str(body / "PRIMARY_IMPORTED_BODY_RESULT.json")], body / "job_primary", env, args.minimum_memory_gib * GIB)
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
    save(out / "STRONG_AUDIT_RESULT.json", {"schema": "PUBLIC_FRESH_WHOLE772_STRONG_AUDIT_RESULT_V2", "fresh_whole_source_strong_audit_pass": True,
         "all21_reference_and_kernel_components_actual_zero": True, "all4_full_imported_body_contexts_actual_zero": True,
         "historical_certificate_or_project_object_reused": False, "aliases": [], "trust_level": 0,
         "modules": 772, "RAW_unique": 13345, "RAW_occurrences": 13379, "exact_duplicates": 34,
         "semantic_PROJECT_roots": 13342, "canonical_PUBLIC_borrowed_roots": 3,
         "actual_PROJECT_context_replayed_unique": 13343, "PUBLIC_also_replayed": [display[x] for x in extra],
         "complete_global_import_modules": W["module_count"], "actual_complete_serialized_parts": W["part_count"],
         "actual_components": evidence, "imported_body_components": body_evidence,
         "fresh_build": ref(result_path), "before": ref(out / "BEFORE_INPUT_GUARDS.json"), "after": ref(out / "AFTER_INPUT_GUARDS.json"),
         "closed_evidence_guard": ref(out / "CLOSED_EVIDENCE_INPUT_GUARDS.json"),
         "auditor_source_manifest": ref(AUDIT / "AUDIT_SOURCE_MANIFEST.json"),
          "Lake_producer_adapter_source_packet": ref(local_path(args.producer_adapter_source_packet)),
          "fresh_build_producer_scope": "One genuine complete official Lake library target; no per-module process waits asserted.",
         "scope": "Exact pinned772 Lean statements and complete reachable imported bodies; manuscript correspondence/publication selection documented separately."})


def main():
    global ROOT, AUDIT
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--repository-root", required=True)
    ap.add_argument("--producer-adapter-source-packet", required=True)
    ap.add_argument("--reviewed-producer-adapter-packet-sha256", required=True)
    ap.add_argument("--reviewed-build-source-packet-sha256", required=True)
    ap.add_argument("--build-result", required=True)
    ap.add_argument("--build-source-packet", required=True)
    ap.add_argument("--runtime", required=True)
    ap.add_argument("--public-root", action="append", required=True)
    ap.add_argument("--output", required=True)
    ap.add_argument("--reviewed-audit-packet-sha256", required=True)
    ap.add_argument("--quiescent-inputs", action="store_true")
    ap.add_argument("--minimum-memory-gib", type=int, default=10)
    args = ap.parse_args()
    try:
        ROOT = local_path(args.repository_root).resolve(strict=True)
        AUDIT = ROOT / "audit_tools"
        need(args.minimum_memory_gib >= 1, "Memory admission cannot be below the fixed1GiB safeguard")
        perform(args)
    except Exception as error:
        print("STRONG_AUDIT_HOLD: " + type(error).__name__ + ": " + str(error), file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
