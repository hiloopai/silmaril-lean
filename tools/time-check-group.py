"""Time full-suite Make groups relative to the parallel phase.

Start is end_s minus wall_s. Durations overlap and must not be summed.
"""
import contextlib
import os
import re
import subprocess
import sys
import time


def scope(make, jobs, *groups):
    # Query the default scope, never the parent's CHECK_TARGETS override.
    env = dict(os.environ, MAKEFLAGS="", MAKEOVERRIDES="", GNUMAKEFLAGS="", LC_ALL="C")
    env.pop("CHECK_TARGETS", None)
    probe = subprocess.run([make, "--no-print-directory", "-sp", "scope", "BASE=",
                            f"CHECK_JOBS={jobs}", "CHECK_GROUP_BUILD=:"],
                           env=env, stdout=subprocess.PIPE, text=True)
    if probe.returncode:
        return
    targets, _, database = probe.stdout.partition("\n")
    # Separate submakes must not duplicate a shared prerequisite. Only time
    # disjoint phony trees. Unknown database formats keep the original graph.
    rules = dict(re.findall(r"^([a-z0-9-]+):([^\n]*)\n#  Phony target ", database, re.M))
    pending = list(groups)
    while pending:
        deps = rules.pop(pending.pop(), None)
        if deps is None:
            return
        pending.extend(deps.split())
    print(targets)


def time_group(origin, *command):
    start = time.monotonic()
    # Keep Make's pipe jobserver descriptors open. Do not capture recipe output.
    rc = subprocess.call(command, close_fds=False)
    end = time.monotonic()
    status = rc if rc >= 0 else 128 - rc
    with contextlib.suppress(ValueError, OSError):
        elapsed = end - float(origin)
        if 0 <= end - start <= elapsed <= 86400:
            # A single write with both newlines survives parallel progress dots.
            line = (f"\nmake-group {command[-1]} wall_s={end - start:.3f} "
                    f"end_s={elapsed:.3f} exit={status}\n")
            os.write(2, line.encode())
    return status


if __name__ == "__main__":
    if sys.argv[1] == "scope":
        scope(*sys.argv[2:])
    else:
        sys.exit(time_group(*sys.argv[1:]))
