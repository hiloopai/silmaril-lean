"""Time fresh kernel reductions on two megabyte units. Run under lake env on Linux."""

import os
from pathlib import Path
import statistics
import time

ROOT = Path(__file__).resolve().parents[2]


def measure(case):
    # Invoke Lean on source even if Lake has cached the test module.
    source = f"Silmaril/Dwarf/Info/Packed/{case}Tests.lean"
    args = ["lean", "-j1", "-DautoImplicit=false", "-DwarningAsError=true", source]
    start = time.perf_counter()
    pid = os.posix_spawnp(args[0], args, os.environ)
    _, status, usage = os.wait4(pid, 0)
    elapsed = time.perf_counter() - start
    if status:
        raise SystemExit(f"{case} proof failed with status {os.waitstatus_to_exitcode(status)}")
    return elapsed, usage.ru_maxrss / 1024


if __name__ == "__main__":
    os.chdir(ROOT)
    for case in ("Block", "Dense"):
        wall, peak = zip(*(measure(case) for _ in range(3)))
        print(f"{case}, median {statistics.median(wall):.3f}s, "
              f"range {min(wall):.3f}–{max(wall):.3f}s, peak RSS {max(peak):.1f} MiB")
