#!/usr/bin/env python3
"""Verify the exact source-only release payload; never asserts proof/build success."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]

def require(ok, message):
    if not ok:
        raise RuntimeError(message)

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def load(name):
    return json.loads((ROOT / name).read_text(encoding="utf-8"))

def release_file(relative):
    require(isinstance(relative, str) and relative, "Empty release path")
    name = Path(relative)
    require(not name.is_absolute() and ".." not in name.parts, "Unsafe release path")
    path = ROOT / name
    require(path.is_file() and not path.is_symlink(), "Missing or linked release file: " + relative)
    try:
        path.resolve(strict=True).relative_to(ROOT)
    except ValueError:
        raise RuntimeError("Release path escaped repository: " + relative)
    return path

def audit_packet_closure():
    baseline_sha = "adcbdcbd2711063f1102f2893ad6df943b0dc452a444ce73e3b6d18a30eb66d9"
    producer_sha = "19b68c9c53f802e33deac5756041299204d87fa7e77d320e5a633da579b153a5"
    adapter_sha = "1dbee47ca8c4f87254bc734080091587736e6d27e43bd46647e9038deee56eaa"
    specifications = [
        ("audit_tools/AUDIT_SOURCE_MANIFEST.json", baseline_sha,
         "PUBLIC_PORTABLE_FRESH_STRONG_AUDIT_SOURCE_PACKET_V1"),
        ("scripts/public_lake/FROZEN_LAKE_BUILD_SOURCE_PACKET001.json", producer_sha,
         "FROZEN_PRIVATE_FRESH_PUBLIC772_SINGLE_LAKE_PRODUCER_SOURCE_PACKET_V1"),
        ("scripts/strong_lake/FROZEN_LAKE_STRONG_PRODUCER_ADAPTER_SOURCE_PACKET002.json", adapter_sha,
         "PUBLIC_FRESH_LAKE_STRONG_PRODUCER_ADAPTER_SOURCE_PACKET_V2")]
    required, packets = set(), []
    for relative, expected, schema in specifications:
        path = release_file(relative)
        require(sha(path) == expected, "Changed selected audit packet: " + relative)
        packet = load(relative)
        require(packet["schema"] == schema, "Selected audit packet schema differs")
        packets.append(packet)
        required.add(relative)
    for relative, expected in packets[0]["file_sha256"].items():
        require(sha(release_file(relative)) == expected, "Changed baseline audit payload: " + relative)
        required.add(relative)
    producer_directory = Path(specifications[1][0]).parent
    for name, record in packets[1]["file_pins"].items():
        relative = (producer_directory / name).as_posix()
        path = release_file(relative)
        require(sha(path) == record["sha256"] and path.stat().st_size == record["bytes"],
                "Changed Lake producer payload: " + relative)
        required.add(relative)
    for relative, record in packets[1]["repository_pins"].items():
        path = release_file(relative)
        require(sha(path) == record["sha256"] and path.stat().st_size == record["bytes"],
                "Changed Lake producer repository input: " + relative)
        required.add(relative)
    adapter_directory = Path(specifications[2][0]).parent
    for name, expected in packets[2]["file_sha256"].items():
        relative = (adapter_directory / name).as_posix()
        require(sha(release_file(relative)) == expected, "Changed Lake adapter payload: " + relative)
        required.add(relative)
    require(packets[2]["base_audit_source_packet_sha256"] == baseline_sha
            and packets[2]["Lake_producer_Source_packet_sha256"] == producer_sha,
            "Adapter/base/producer packet join differs")
    eight = {
        "scripts/public_lake/build_public_lake.py",
        "scripts/public_lake/PRODUCER_SCHEMA.json",
        "scripts/public_lake/FROZEN_LAKE_BUILD_SOURCE_PACKET001.json",
        "scripts/strong_lake/strong_audit_v2.py",
        "scripts/strong_lake/FROZEN_LAKE_STRONG_PRODUCER_ADAPTER_SOURCE_PACKET002.json",
        "scripts/strong_lake/EXACT_BASELINE_TO_LAKE_PRODUCER_ADAPTER.diff",
        "scripts/strong_lake/README.md",
        "scripts/strong_lake/SOURCE_ONLY_QA.json"}
    require(eight <= required, "Selected three packets omit a required new payload")
    for relative in eight:
        release_file(relative)
    return required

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
        path = ROOT / expected
        require(path.is_file() and not path.is_symlink(), "Missing or linked source")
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
    lock = load("dependency-lock.json")
    require((ROOT / "lean-toolchain").read_text().strip() == lock["lean"]["toolchain"], "Toolchain mismatch")
    require(len(lock["packages"]) == 9 and len({p["name"] for p in lock["packages"]}) == 9, "Incomplete dependencies")
    for patch in lock["patches"]:
        path = ROOT / patch["release_source"]
        require(sha(path) == patch["sha256"], "Changed bundled dependency patch")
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
        tracked = subprocess.check_output(["git", "ls-files", "-z"], cwd=ROOT).decode("utf-8", "strict").split("\0")
        tracked = {name for name in tracked if name}
        require(tracked == set(listed) | {"RELEASE_MANIFEST.json"}, "Release manifest is not the exact tracked file set")
        required = source_paths | audit_packet_closure() | {
            "README.md", "SOURCE_MANIFEST.json", "dependency-lock.json", "lean-toolchain",
            "lakefile.lean", "lake-manifest.json", "scripts/verify_source_manifest.py",
            ".github/workflows/source-integrity.yml"}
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
