#!/usr/bin/env python3
"""Verify the exact source-only release payload; never asserts proof/build success."""
import argparse
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
SELECTION = "NATIVE435_PUBLIC_VERIFICATION_SOURCE_SELECTION.json"
PACKET_ROLES = {"lean_audit", "lake_producer", "strong_driver"}
LEAN_MODULES = {
    "Native435ScopeContract", "RawOLeanReconciliation", "RawOLeanClosure",
    "OfficialReplayModuleBatches", "ReplayControlsAndAxioms753", "ProjectionReferenceV2",
    "ImportedRawReachableV2", "Std3Containment", "SingleEnvironmentRaw",
    "CanonicalCompleteWitness", "SingleEnvironmentContext", "PortableOwnerKernel",
    "Operator30PartsProbe", "FullImportedBody", "Native435Discover"}
REPO_INPUTS = {
    "README.md", "SOURCE_MANIFEST.json", "dependency-lock.json", "lean-toolchain",
    "lakefile.lean", "lake-manifest.json", "scripts/verify_source_manifest.py",
    ".github/workflows/source-integrity.yml"}
FORBIDDEN_PARTS = {".git", ".lake", "verification_results", "__pycache__", "node_modules"}
FORBIDDEN_SUFFIXES = {".olean", ".server", ".private", ".o", ".a", ".so", ".dll", ".exe", ".pyc"}

def require(ok, message):
    if not ok:
        raise RuntimeError(message)

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def unique_object(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "Duplicate JSON object key: " + key)
        result[key] = value
    return result


def load(name):
    return json.loads(release_file(name).read_text(encoding="utf-8", errors="strict"),
                      object_pairs_hook=unique_object)


def relative_path(relative, allow_root=False):
    require(isinstance(relative, str), "Release path must be a string")
    if relative == "" and allow_root:
        return PurePosixPath()
    require(relative and not any(ord(c) < 32 for c in relative)
            and "\\" not in relative and ":" not in relative, "Unsafe/non-POSIX release path")
    path = PurePosixPath(relative)
    require(not path.is_absolute() and path.as_posix() == relative
            and all(x not in (".", "..", "") for x in relative.split("/")), "Unsafe release path")
    require(not (set(path.parts) & FORBIDDEN_PARTS)
            and path.suffix not in FORBIDDEN_SUFFIXES, "Non-source publication path")
    return path


def release_file(relative):
    name = relative_path(relative)
    path = ROOT
    for component in name.parts:
        path = path / component
        require(not path.is_symlink(), "Linked release route: " + relative)
    require(path.is_file(), "Missing release file: " + relative)
    try:
        path.resolve(strict=True).relative_to(ROOT)
    except ValueError:
        raise RuntimeError("Release path escaped repository: " + relative)
    return path


def checked_pin(relative, record, pins):
    require(isinstance(record, dict) and type(record.get("bytes")) is int
            and record["bytes"] >= 0 and isinstance(record.get("sha256"), str)
            and re.fullmatch(r"[0-9a-f]{64}", record["sha256"]), "Invalid source pin")
    require(relative not in (SELECTION, "RELEASE_MANIFEST.json"), "Cyclic/self-hashed publication metadata")
    path = release_file(relative)
    expected = (record["bytes"], record["sha256"])
    require(relative not in pins or pins[relative] == expected, "Conflicting source pin: " + relative)
    require(path.stat().st_size == expected[0] and sha(path) == expected[1], "Changed selected file: " + relative)
    pins[relative] = expected
    return relative


def pin_records(value, required=True):
    if isinstance(value, dict):
        require(value or not required, "Empty selected packet pin map")
        return list(value.items())
    require(isinstance(value, list) and (value or not required), "Selected packet pins require a map/list")
    result = []
    seen = set()
    for row in value:
        require(isinstance(row, dict) and isinstance(row.get("path"), str)
                and row["path"] not in seen, "Invalid/repeated selected packet path")
        seen.add(row["path"])
        result.append((row["path"], row))
    return result


def tracked_release_files():
    data = subprocess.check_output(["git", "ls-files", "--stage", "-z"], cwd=ROOT)
    result = set()
    for item in data.decode("utf-8", "strict").split("\0"):
        if not item:
            continue
        header, name = item.split("\t", 1)
        mode, blob, stage = header.split()
        require(mode in {"100644", "100755"} and stage == "0", "Linked/submodule/unmerged tracked entry")
        relative_path(name)
        require(name not in result, "Repeated tracked release entry")
        result.add(name)
    return result


def check_dependency_lock(lock):
    require(lock["lean"]["version"] == "4.35.0"
            and lock["lean"]["toolchain"] == "leanprover/lean4:v4.35.0", "Expected the native4.35 source toolchain")
    require(release_file("lean-toolchain").read_text(encoding="utf-8").strip()
            == lock["lean"]["toolchain"], "Toolchain mismatch")
    packages = lock["packages"]
    require(isinstance(packages, list) and len(packages) == 9, "Incomplete nine-package lock")
    by = {p["name"]: p for p in packages}
    require(len(by) == 9, "Repeated dependency name")
    for row in packages:
        require(isinstance(row["name"], str) and re.fullmatch(r"[A-Za-z0-9_-]+", row["name"])
                and isinstance(row["rev"], str) and re.fullmatch(r"[0-9a-f]{40}", row["rev"]), "Unpinned dependency")
        require(isinstance(row["url"], str) and re.fullmatch(r"https://github\.com/[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+/?", row["url"]),
                "Dependency URL is not a credential-free public GitHub URL")
    lake = load("lake-manifest.json")
    actual = {p["name"]: p for p in lake["packages"]}
    require(len(lake["packages"]) == len(actual) == 9 and set(actual) == set(by), "Lake/dependency lock package sets differ")
    for name, row in by.items():
        require(actual[name]["rev"] == row["rev"], "Lake/dependency commit differs: " + name)
        if "url" in actual[name]:
            require((actual[name]["url"].rstrip("/")[:-4] if actual[name]["url"].rstrip("/").endswith(".git") else actual[name]["url"].rstrip("/"))
                    == (row["url"].rstrip("/")[:-4] if row["url"].rstrip("/").endswith(".git") else row["url"].rstrip("/")), "Lake/dependency URL differs")
    for patch in lock.get("patches", []):
        require(isinstance(patch["sha256"], str) and re.fullmatch(r"[0-9a-f]{64}", patch["sha256"])
                and sha(release_file(patch["release_source"])) == patch["sha256"], "Changed dependency source patch")

def audit_packet_closure():
    selection = load(SELECTION)
    require(selection["schema"] == "NATIVE435_PUBLIC_VERIFICATION_SOURCE_SELECTION_V1"
            and selection["Lean_version"] == "4.35.0"
            and selection["project_modules"] == 772, "Wrong native435 publication selection")
    specs = selection["packets"]
    require(isinstance(specs, dict) and set(specs) == PACKET_ROLES, "Missing selected packet role")
    require(set(selection["strong_driver_packet_inputs"]) == {"lean_audit", "lake_producer"}
            and len(selection["strong_driver_packet_inputs"]) == 2, "Strong driver source-input selection is incomplete")
    pins, closures = {}, {}
    for role, descriptor in specs.items():
        relative = descriptor["path"]
        checked_pin(relative, descriptor, pins)
        packet = load(relative)
        require(isinstance(descriptor["schema"], str) and descriptor["schema"]
                and packet["schema"] == descriptor["schema"], "Selected packet schema differs")
        for key in ("Lean_version", "target_Lean_version"):
            if key in packet:
                require(packet[key] == "4.35.0", "Selected packet targets another Lean version")
        base = relative_path(descriptor["payload_base"], allow_root=True)
        closure = {relative}
        for name, record in pin_records(packet["file_pins"]):
            part = relative_path(name)
            target = (base / part).as_posix()
            require(target != relative, "Packet attempts to hash itself")
            closure.add(checked_pin(target, record, pins))
        if "repository_pins" in packet:
            for name, record in pin_records(packet["repository_pins"], required=False):
                require(name != relative, "Packet repository pins hash itself")
                closure.add(checked_pin(name, record, pins))
        closures[role] = closure
    require(len({specs[r]["path"] for r in specs}) == 3, "Packet roles alias one physical path")
    repo_pins = selection["repository_pins"]
    require(isinstance(repo_pins, dict) and REPO_INPUTS <= set(repo_pins), "Missing selected repository input")
    for relative, record in repo_pins.items():
        checked_pin(relative, record, pins)
    roles = selection["role_sources"]
    require(isinstance(roles, dict) and set(roles) == {"lake_producer", "strong_driver", "lean_modules"}, "Source role mapping differs")
    for role in ("lake_producer", "strong_driver"):
        path = roles[role]
        require(isinstance(path, str) and path.endswith(".py") and path in closures[role], "Packet omits its selected controller")
    require(PurePosixPath(roles["strong_driver"]).name == "strong_audit435.py", "Missing native435 strong controller")
    lean = roles["lean_modules"]
    require(isinstance(lean, dict) and set(lean) == LEAN_MODULES
            and len(set(lean.values())) == len(LEAN_MODULES), "Missing/repeated selected Lean tool module")
    for module, relative in lean.items():
        require(PurePosixPath(relative).name == module + ".lean"
                and relative in closures["lean_audit"], "Lean audit packet omits selected helper: " + module)
    require(roles["lake_producer"] != roles["strong_driver"], "Build/audit controller roles alias")
    return set(pins) | {SELECTION}

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--release-manifest", action="store_true")
    args = parser.parse_args()
    manifest = load("SOURCE_MANIFEST.json")
    rows = manifest["source_records"]
    order = manifest["topological_order"]
    require(len(rows) == len(order) == 772, "Expected all 772 modules")
    by = {row["module"]: row for row in rows}
    require(len(by) == 772 and set(by) == set(order), "Non-bijective module list")
    source_paths = set()
    seen = set()
    total = 0
    for name in order:
        row = by[name]
        expected = "src/" + name.replace(".", "/") + ".lean"
        require(row["relative_source"] == expected, "Module/source route mismatch")
        path = release_file(expected)
        require(sha(path) == row["sha256"] and path.stat().st_size == row["bytes"], "Changed source: " + name)
        require(set(row["project_imports"]) <= seen, "Non-topological project import")
        seen.add(name)
        source_paths.add(expected)
        total += row["bytes"]
    actual = {p.relative_to(ROOT).as_posix() for p in (ROOT / "src").rglob("*.lean")}
    require(actual == source_paths and total == manifest["source_bytes"], "Extra/missing source")
    reachable = set()
    todo = [manifest["entry"]]
    while todo:
        name = todo.pop()
        if name not in reachable:
            require(name in by, "Unknown project entry/import")
            reachable.add(name)
            todo.extend(by[name]["project_imports"])
    require(reachable == set(by), "Entry does not reach every module")
    require(manifest.get("source_root") == "src"
            and manifest.get("entry") == "FractalArticle.AllConclusions"
            and manifest.get("entry_reaches_all") is True
            and manifest["project_edges"] == sum(len(row["project_imports"]) for row in rows),
            "Source graph summary differs")
    lock = load("dependency-lock.json")
    check_dependency_lock(lock)
    payload_files = None
    if args.release_manifest:
        payload = load("RELEASE_MANIFEST.json")
        payload_files = len(payload["files"])
        listed = [row["path"] for row in payload["files"]]
        require(len(listed) == len(set(listed)), "Duplicate release path")
        require("RELEASE_MANIFEST.json" not in listed, "Release manifest must not hash itself")
        for row in payload["files"]:
            path = release_file(row["path"])
            require(path.stat().st_size == row["bytes"] and sha(path) == row["sha256"], "Changed release file: " + row["path"])
        tracked = tracked_release_files()
        require(tracked == set(listed) | {"RELEASE_MANIFEST.json"}, "Release manifest is not the exact tracked file set")
        required = source_paths | audit_packet_closure() | {
            "README.md", "SOURCE_MANIFEST.json", "dependency-lock.json", "lean-toolchain",
            "lakefile.lean", "lake-manifest.json", "scripts/verify_source_manifest.py",
            ".github/workflows/source-integrity.yml", SELECTION}
        require(required <= set(listed), "Release manifest omits selected source/tool/packet inputs")
    print(json.dumps({"exact_source_payload_pass": True, "project_modules": 772,
                      "project_bytes": total, "entry_reaches_all": True,
                      "release_payload_files": payload_files,
                      "exact_tracked_release_set_and_selected_packet_closure_pass": True if args.release_manifest else None,
                      "compiler_executed_by_this_check": False,
                      "whole_proof_acceptance_claimed_by_this_check": False}, sort_keys=True))
    return 0

if __name__ == "__main__":
    sys.exit(main())
