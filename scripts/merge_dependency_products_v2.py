#!/usr/bin/env python3
"""Copy freshly built pinned dependency products to one clean PUBLIC import root.

Run only after the dependency build has naturally completed and its package trees
have no active writers. This is a byte-preserving copy, not a proof verification.
No old accepted project build tree or public binary cache is an input.
"""
import argparse
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import stat
import time

REPOSITORY = Path(__file__).resolve().parent.parent


def require(value, message):
    if not value:
        raise RuntimeError(message)


def sha(path):
    value = hashlib.sha256()
    with Path(path).open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            value.update(block)
    return value.hexdigest()


def read(path):
    return json.loads(Path(path).read_text(encoding="utf-8", errors="strict"))


def save(path, value):
    with Path(path).open("x", encoding="utf-8", newline="\n") as stream:
        json.dump(value, stream, indent=2)
        stream.write("\n")


def route(value):
    text = str(value).replace("\\", "/").rstrip("/")
    match = re.fullmatch(r"([A-Za-z]):/(.+)", text)
    if match:
        text = "/mnt/" + match.group(1).lower() + "/" + match.group(2)
    require(text.startswith("/") and all(p not in {".", ".."} for p in text.split("/")), "Expected an absolute normalized input route")
    return text


def under(path, root):
    path = Path(path).resolve()
    require(path == root or root in path.parents, "Path escapes the repository: " + str(path))
    return path


def stamp(path):
    value = os.stat(str(path), follow_symlinks=False)
    require(stat.S_ISREG(value.st_mode), "Expected ordinary file: " + str(path))
    return (value.st_dev, value.st_ino, value.st_size, value.st_mtime_ns, value.st_ctime_ns)


def ordinary_files(root):
    """Enumerate every file without following links or omitting sidecar parts."""
    if not root.exists():
        require(not root.is_symlink(), "Broken product-root symlink")
        return []
    require(root.is_dir() and not root.is_symlink() and root.resolve() == root.absolute(), "Product root must be an ordinary fixed directory without ancestor aliases")
    rows = []
    def visit(directory):
        for entry in sorted(os.scandir(str(directory)), key=lambda item: item.name):
            path = Path(entry.path)
            kind = entry.stat(follow_symlinks=False).st_mode
            require(not entry.is_symlink(), "Links in fresh dependency products require explicit independent handling: " + str(path))
            if stat.S_ISDIR(kind):
                visit(path)
            elif stat.S_ISREG(kind):
                require(root.resolve() in path.resolve().parents, "Product escaped its declared root")
                rows.append(path)
            else:
                raise RuntimeError("Special file in dependency products: " + str(path))
    visit(root)
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workspace-repo", type=Path, default=REPOSITORY)
    parser.add_argument("--build-receipt", type=Path, required=True)
    parser.add_argument("--bootstrap-source", type=Path, default=Path("scripts/prepare_dependencies_v5.py"), help="Reviewed dependency producer Source, relative to this repository")
    parser.add_argument("--bootstrap-source-sha256", required=True, help="Exact independently selected producer Source SHA, also required in the actual build receipt")
    parser.add_argument("--output", type=Path, required=True, help="Fresh verification_results directory; creates public/ and native_artifacts/")
    parser.add_argument("--ack-no-active-dependency-writers", action="store_true", help="Required explicit quiescent-copy contract; not a live process detector")
    args = parser.parse_args()
    repo = args.workspace_repo.resolve(strict=True)
    require(repo == REPOSITORY, "Run the script from its own intact repository")
    output = under(args.output, repo)
    require((repo / "verification_results").resolve() in output.parents and not output.exists(), "Select a fresh verification_results output; preserve existing results")
    require(args.ack_no_active_dependency_writers, "Wait for all dependency compilers/writers to finish before copying")
    lock_path, manifest_path = repo / "dependency-lock.json", repo / "SOURCE_MANIFEST.json"
    lock, manifest = read(lock_path), read(manifest_path)
    require(lock["schema"] == "PUBLIC_FRACTAL_DEPENDENCY_LOCK_V1" and manifest["modules"] == 772, "Unexpected frozen input scope")
    require(not args.bootstrap_source.is_absolute() and ".." not in args.bootstrap_source.parts, "Bootstrap Source must be a relative repository path")
    require(re.fullmatch(r"[0-9a-f]{64}", args.bootstrap_source_sha256) is not None, "Expected producer Source SHA must be exact lowercase hex")
    bootstrap = under(repo / args.bootstrap_source, repo)
    bootstrap_sha = args.bootstrap_source_sha256
    require(bootstrap.is_file() and sha(bootstrap) == bootstrap_sha, "Dependency preparation Source differs from the explicit reviewed selection")
    build_path = under(args.build_receipt, repo)
    build = read(build_path)
    require(build["schema"] == "PUBLIC_PINNED_DEPENDENCY_PREPARATION_RESULT_V2" and build["stage"] == "build", "Expected actual dependency build result")
    require(build["needed_dependency_closure_build_pass"] is True and build["all185_explicit_PROJECT_external_boundaries_built"] is True and build["input_pins_unchanged"] is True and build["validation_error"] is None, "Dependency build did not genuinely pass")
    require(build["preparation_Source_sha256"] == bootstrap_sha and route(build["repository"]) == route(repo), "Dependency build belongs to another Source/repository")
    require(build["dependency_lock_sha256"] == sha(lock_path) and build["source_manifest_sha256"] == sha(manifest_path), "Dependency build selected different inputs")
    require(build["no_public_binary_cache_requested"] is True and build["PROJECT_objects_built_or_copied"] is False, "Unexpected inherited proof cache")
    project = {row["module"] for row in manifest["source_records"]}
    boundary = sorted({name for row in manifest["source_records"] for name in row["external_imports"]})
    require(len(project) == 772 and len(boundary) == 185 and not (project & set(boundary)), "PROJECT/dependency boundary changed")
    project_prefixes = {module.replace(".", "/") for module in project}
    packages = lock["packages"]
    require(len(packages) == 9 and len({p["name"] for p in packages}) == 9, "Expected all nine pinned source packages")
    fixed = {str(p): sha(p) for p in [Path(__file__).resolve(), bootstrap, lock_path, manifest_path, build_path]}
    actual_targets = []
    for record in build["actual_waits"]:
        path = Path(route(record["path"])).resolve(strict=True)
        require(path.is_file() and sha(path) == record["sha256"], "Actual dependency subprocess wait changed")
        wait = read(path)
        require(wait["actual_exit"] == 0 and wait["natural_wait"] is True and wait["signals_sent"] is False, "Dependency subprocess did not close naturally zero")
        require(wait["argv"] == record["argv"] and wait["actual_pid"] == record["actual_pid"], "Actual dependency wait identity differs from result")
        fixed[str(path)] = record["sha256"]
        argv = wait["argv"]
        if len(argv) == 5 and argv[1:4] == ["--no-cache", "--rehash", "build"]:
            require(argv[0] == build["actual_Lake_path"], "Dependency target used another Lake")
            actual_targets.append(argv[4])
    require(actual_targets == ["+" + name + ":olean" for name in boundary], "Actual 185 target sequence incomplete or different")
    before_path, after_path = build_path.parent / "BEFORE_INPUT_GUARDS.json", build_path.parent / "AFTER_INPUT_GUARDS.json"
    before, after = read(before_path), read(after_path)
    require(before["all_exact"] is True and after["all_unchanged"] is True and after["changed"] == [], "Dependency build input guards failed")
    for raw, expected in before["files"].items():
        path = Path(route(raw)).resolve(strict=True)
        require(path.is_file() and sha(path) == expected, "Dependency build input pin changed before merge")
        fixed[str(path)] = expected
    for path in (before_path, after_path):
        fixed[str(path)] = sha(path)
    output.mkdir(parents=True, exist_ok=False)
    save(output / "BEFORE_INPUT_GUARDS.json", {"files": fixed, "all_exact": True})
    public, artifacts = output / "public", output / "native_artifacts"
    public.mkdir()
    artifacts.mkdir()
    start, tick = datetime.datetime.now(datetime.timezone.utc).isoformat(), time.monotonic()
    exported, provider_stats, aliases, native, error = {}, {}, {}, [], None
    packages_seen, casefold = [], {}
    try:
        for package in packages:
            name = package["name"]
            require(re.fullmatch(r"[A-Za-z][A-Za-z0-9_-]*", name), "Unsafe package name")
            package_path = under(repo / ".lake/packages" / name, repo)
            require(not package_path.is_symlink() and (package_path / ".git").is_dir(), "Expected preserved pinned source checkout")
            # The successful build already qualified real HEAD/config/patches.
            # Retain their source-path identity and complete product provenance here.
            lean_root = package_path / ".lake/build/lib/lean"
            rows = ordinary_files(lean_root)
            packages_seen.append({"name": name, "url": package["url"], "rev": package["rev"], "lean_product_files": len(rows)})
            for origin in rows:
                relative = origin.relative_to(lean_root).as_posix()
                # Name paths have no dots until the leaf artifact suffix.
                artifact_module = relative.split(".", 1)[0]
                require(artifact_module not in project_prefixes, "PROJECT artifact pollution in dependency products: " + relative)
                segments = relative.split("/")
                for count in range(1, len(segments) + 1):
                    prefix = "/".join(segments[:count])
                    key = prefix.casefold()
                    require(key not in casefold or casefold[key] == prefix, "Cross-platform case-insensitive product collision")
                    casefold[key] = prefix
                destination = public / relative
                signature = stamp(origin)
                destination.parent.mkdir(parents=True, exist_ok=True)
                if relative in exported:
                    digest = sha(origin)
                    require(exported[relative]["sha256"] == digest and exported[relative]["bytes"] == origin.stat().st_size, "Conflicting dependency products: " + relative)
                    aliases.setdefault(relative, []).append({"package": name, "source": str(origin), "sha256": digest})
                else:
                    digest = hashlib.sha256()
                    with origin.open("rb") as src, destination.open("xb") as dst:
                        for block in iter(lambda: src.read(1024 * 1024), b""):
                            digest.update(block)
                            dst.write(block)
                    digest = digest.hexdigest()
                    require(sha(destination) == digest, "Copied dependency product did not match source bytes")
                    exported[relative] = {"package": name, "source": str(origin), "sha256": digest, "bytes": signature[2]}
                require(stamp(origin) == signature, "Dependency product changed during copy")
                provider_stats[str(origin)] = signature
            # Retain all non-Lean native/IR build products separately, not on the
            # import path. Never infer that an external .so is loaded by the
            # unchanged project compiler's LD_LIBRARY_PATH.
            extra = []
            for part in ("lib", "ir"):
                part_root = package_path / ".lake/build" / part
                for origin in ordinary_files(part_root):
                    if part == "lib" and lean_root in origin.parents:
                        continue
                    extra.append((part, part_root, origin))
            for part, part_root, origin in extra:
                relative = origin.relative_to(part_root)
                require(relative.as_posix().split(".", 1)[0] not in project_prefixes, "PROJECT artifact pollution in native/IR products")
                destination = artifacts / name / part / relative
                destination.parent.mkdir(parents=True, exist_ok=True)
                signature, digest = stamp(origin), hashlib.sha256()
                with origin.open("rb") as src, destination.open("xb") as dst:
                    for block in iter(lambda: src.read(1024 * 1024), b""):
                        digest.update(block)
                        dst.write(block)
                require(sha(destination) == digest.hexdigest() and stamp(origin) == signature, "Extra native/IR copy changed")
                provider_stats[str(origin)] = signature
                native.append({"package": name, "relative_product": part + "/" + relative.as_posix(), "source": str(origin), "copied_to": str(destination), "sha256": digest.hexdigest(), "bytes": signature[2]})
        require(all(name.replace(".", "/") + ".olean" in exported for name in boundary), "A directly imported dependency .olean is missing")
        for raw, expected in provider_stats.items():
            require(stamp(Path(raw)) == expected, "A dependency product changed before merge closure")
    except Exception as exception:
        error = repr(exception)
    changed = [raw for raw, expected in fixed.items() if not Path(raw).is_file() or sha(raw) != expected]
    save(output / "AFTER_INPUT_GUARDS.json", {"files_checked": len(fixed), "changed": changed, "all_unchanged": not changed, "product_stats_rechecked": len(provider_stats)})
    save(output / "PUBLIC_PRODUCT_MANIFEST.json", {"public_root": str(public), "files": exported, "identical_path_aliases": aliases, "native_artifacts": native})
    dynamic = [str(public / rel) for rel in exported if rel.endswith((".so", ".dylib", ".dll")) or ".so." in rel] + [row["copied_to"] for row in native if row["relative_product"].endswith((".so", ".dylib", ".dll")) or ".so." in row["relative_product"]]
    passed = error is None and not changed
    result = {"schema": "FRESH_PINNED_PUBLIC_PRODUCT_MERGE_V1", "merge_copy_pass": passed, "repository": str(repo), "public_root": str(public), "native_artifact_root": str(artifacts), "dependency_build_receipt_sha256": sha(build_path), "dependency_producer_Source": str(bootstrap), "dependency_producer_Source_sha256": bootstrap_sha, "source_manifest_sha256": sha(manifest_path), "dependency_lock_sha256": sha(lock_path), "packages": packages_seen, "public_files": len(exported), "public_bytes": sum(row["bytes"] for row in exported.values()), "native_artifact_files": len(native), "dynamic_libraries_requiring_explicit_runtime_route_review": dynamic, "runtime_route_review_required_before_use": bool(dynamic), "PROJECT_objects_copied": False, "all185_boundary_oleans_present": passed, "all_ordinary_files_and_sidecar_parts_copied": passed, "source_products_quiescent_contract_acknowledged": args.ack_no_active_dependency_writers, "products_stream_hashed_and_destination_byte_hash_compared": passed, "source_products_final_content_rehash_performed": False, "source_products_stat_rechecked": passed, "input_pins_unchanged": not changed, "validation_error": error, "UTC_start": start, "UTC_end": datetime.datetime.now(datetime.timezone.utc).isoformat(), "monotonic_elapsed_seconds": time.monotonic() - tick, "whole772_acceptance": False, "independent_kernel_or_imported_body_acceptance": False}
    save(output / "RESULT.json", result)
    print(json.dumps({"pass": passed, "result": str(output / "RESULT.json"), "public_root": str(public), "dynamic_libraries": len(dynamic)}))
    if not passed:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
