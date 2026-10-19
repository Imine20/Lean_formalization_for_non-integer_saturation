"""One owned native Lean compiler, with genuine Linux PID/wait/rusage records."""
import datetime as dt
import json
import os
from pathlib import Path
import resource
import subprocess
import sys
import time


def save(path, value):
    with Path(path).open("x", encoding="utf-8", newline="\n") as stream:
        json.dump(value, stream, indent=2)
        stream.write("\n")


def main():
    job = Path(sys.argv[1])
    spec = json.loads((job / "JOB_SPEC.json").read_text(encoding="utf-8"))
    argv = spec["native_argv"]
    env = dict(os.environ)
    for key in ["LEAN_PATH", "LEAN_SRC_PATH", "LEAN_PLUGIN_PATH", "LEAN_SYSROOT"]:
        env.pop(key, None)
    env.update(spec["native_environment"])
    tick = time.monotonic()
    started = dt.datetime.now(dt.timezone.utc).isoformat()
    before = resource.getrusage(resource.RUSAGE_CHILDREN)
    with (job / "stdout").open("xb") as out, (job / "stderr").open("xb") as err:
        proc = subprocess.Popen(argv, cwd=spec["native_cwd"], env=env,
                                stdin=subprocess.DEVNULL, stdout=out, stderr=err)
        stat = Path("/proc/{}/stat".format(proc.pid)).read_text()
        fields = stat.rsplit(")", 1)[1].split()
        save(job / "LINUX_PID.json", {"pid": proc.pid,
             "start_ticks": int(fields[19]), "argv": argv,
             "UTC_observed": dt.datetime.now(dt.timezone.utc).isoformat()})
        code = proc.wait()
    after = resource.getrusage(resource.RUSAGE_CHILDREN)
    value = {"pid": proc.pid, "actual_exit": code,
             "natural_completion": code >= 0,
             "UTC_start": started,
             "UTC_end": dt.datetime.now(dt.timezone.utc).isoformat(),
             "monotonic_elapsed_seconds": time.monotonic() - tick,
             "max_rss_KiB": after.ru_maxrss,
             "user_seconds": after.ru_utime - before.ru_utime,
             "system_seconds": after.ru_stime - before.ru_stime}
    save(job / "LEAF_RUSAGE.json", value)
    print(json.dumps(value), flush=True)
    return code if code >= 0 else 128 - code


if __name__ == "__main__":
    raise SystemExit(main())
