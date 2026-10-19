"""Read Linux runtime/PUBLIC inputs with their actual POSIX link semantics.

This is a byte/route guard only. It never invokes Lean or changes inputs.
"""
import datetime as dt
import hashlib
import json
import os
from pathlib import Path, PureWindowsPath
import stat
import sys
import time

sys.dont_write_bytecode = True


def require(value, message):
    if not value:
        raise RuntimeError(message)


def digest(path):
    h = hashlib.sha256()
    with Path(path).open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()


def save(path, value):
    with Path(path).open("x", encoding="utf-8", newline="\n") as stream:
        json.dump(value, stream, indent=2)
        stream.write("\n")


def inside(path, roots):
    for root in roots:
        try:
            path.relative_to(root)
            return True
        except ValueError:
            pass
    return False


def main():
    spec_path = Path(sys.argv[1])
    spec = json.loads(spec_path.read_text(encoding="utf-8"))
    job = spec_path.parent
    tick = time.monotonic()
    started = dt.datetime.now(dt.timezone.utc).isoformat()
    proc_stat = Path("/proc/self/stat").read_text(encoding="ascii").rsplit(")", 1)[1].split()
    identity = {"pid": os.getpid(), "start_ticks": int(proc_stat[19]),
                "argv": sys.argv, "UTC_observed": started}
    save(job / "LINUX_PID.json", identity)
    result = {"schema": "PUBLIC772_LINUX_RESOLVED_INPUT_GUARD_V2",
              "actual_linux_pid": identity["pid"], "actual_linux_start_ticks": identity["start_ticks"],
              "UTC_start": started, "guard_pass": False, "validation_error": None,
              "files": {}, "routes": {}, "bytes_hashed": 0,
              "no_Lean_or_compilation_started": True}
    try:
        require(os.name == "posix" and sys.platform.startswith("linux"), "Linux guard required")
        require(digest(__file__) == spec["helper_Source_sha256"], "Guard helper Source changed")
        require(len(spec["project_modules"]) == len(set(spec["project_modules"])) == 772,
                "Guard needs the exact772 module names")
        roots = [(Path(row["native"]).absolute(), row["host"]) for row in spec["scan_roots"]]
        allowed = [Path(p).resolve(strict=True) for p in spec["allowed_native_roots"]]

        def host_key(host_root, relative):
            if spec["host_platform"] == "nt":
                return str(PureWindowsPath(host_root).joinpath(*relative.parts))
            return str(Path(host_root).joinpath(*relative.parts))

        def visit(path, host, ancestors):
            lst = path.lstat()
            resolved = path.resolve(strict=True)
            require(inside(resolved, allowed), "Resolved input escapes approved PUBLIC/runtime: " + str(path))
            target = path.stat()
            key = host
            route = {"native_path": str(path), "resolved": str(resolved),
                     "symlink": stat.S_ISLNK(lst.st_mode),
                     "link": os.readlink(path) if stat.S_ISLNK(lst.st_mode) else None,
                     "kind": "directory" if stat.S_ISDIR(target.st_mode) else "file",
                     "mode": stat.S_IMODE(lst.st_mode)}
            require(key not in result["routes"] or result["routes"][key] == route,
                    "Conflicting input route")
            result["routes"][key] = route
            if stat.S_ISDIR(target.st_mode):
                require(resolved not in ancestors, "Directory symlink cycle: " + str(path))
                following = ancestors | {resolved}
                names = sorted(os.listdir(path))
                for name in names:
                    child_host = (str(PureWindowsPath(host) / name) if spec["host_platform"] == "nt"
                                  else str(Path(host) / name))
                    visit(path / name, child_host, following)
                require(names == sorted(os.listdir(path)), "Input directory changed during enumeration")
            else:
                require(stat.S_ISREG(target.st_mode), "Non-ordinary runtime/PUBLIC input: " + str(path))
                before = (target.st_dev, target.st_ino, target.st_size, target.st_mtime_ns, target.st_ctime_ns)
                sha = digest(path)
                after_stat = path.stat()
                after = (after_stat.st_dev, after_stat.st_ino, after_stat.st_size,
                         after_stat.st_mtime_ns, after_stat.st_ctime_ns)
                require(before == after and path.resolve(strict=True) == resolved,
                        "Input changed during hashing: " + str(path))
                require(key not in result["files"] or result["files"][key] == sha, "Conflicting input bytes")
                if key not in result["files"]:
                    result["bytes_hashed"] += target.st_size
                result["files"][key] = sha

        for native, host in roots:
            require(native.is_dir(), "Required Linux input root missing: " + str(native))
            visit(native, host, set())
        compiler = spec["compiler"]
        visit(Path(compiler["native"]), compiler["host"], set())
        require(result["files"][compiler["host"]] == compiler["sha256"], "Pinned Linux compiler differs")
        for row in spec["project_absence_roots"]:
            root = Path(row)
            for module in spec["project_modules"]:
                path = root / (module.replace(".", "/") + ".olean")
                require(not os.path.lexists(str(path)), "Historical PROJECT object in supplied inputs: " + str(path))
        result["files_checked"] = len(result["files"])
        result["routes_checked"] = len(result["routes"])
        result["all772_PROJECT_object_absences_checked"] = True
        result["all_POSIX_symlinks_followed_and_recorded"] = True
        result["guard_pass"] = True
    except Exception as error:
        result["validation_error"] = type(error).__name__ + ": " + str(error)
    result["UTC_end"] = dt.datetime.now(dt.timezone.utc).isoformat()
    result["monotonic_elapsed_seconds"] = time.monotonic() - tick
    save(job / "NATIVE_INPUT_GUARD.json", result)
    print(json.dumps({k: v for k, v in result.items() if k not in ["files", "routes"]}), flush=True)
    return 0 if result["guard_pass"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
