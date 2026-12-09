"""Concrete smoke tests against the C backend. Independent of summary extraction."""

import hashlib
from pathlib import Path
import subprocess
import sys


def image():
    code = bytes.fromhex((Path(__file__).resolve().parents[1] / "length.hex").read_text())
    if hashlib.sha256(code).hexdigest() != (
        "dfc3f00883926a730c471575e548128850d6ca6c0d41d5c749a6f7296262ae1d"
    ):
        raise ValueError("wrong fixture")
    return code


def run(exe, x, ax=2**64 - 1, target=0x123456789ABC, flags=2, readable=8,
        status=0, fuel=32, error=None):
    args = (image().hex(), x, ax, target, flags, readable, status, fuel)
    proc = subprocess.run([exe], input=" ".join(map(str, args)), timeout=30,
                          text=True, capture_output=True, check=False)
    if error is not None:
        if proc.returncode != 1 or error not in proc.stderr:
            raise ValueError((args, proc.returncode, proc.stderr))
        return
    proc.check_returncode()
    if proc.stderr:
        raise ValueError(proc.stderr)
    return [tuple(map(int, line.split())) for line in proc.stdout.splitlines()]


def smoke(exe):
    cases = [(0, 1), (2**64 - 1, 10)]
    for k in range(1, 10):
        cases += [(128**k - 1, k), (128**k, k + 1)]
    for x, n in cases:
        trace = run(exe, x)
        path = [0, 4, 9] + ([32] if n == 1 else [11] + [16, 19, 23] * (n - 1) + [25])
        if [r[0] for r in trace] != path or trace[-1][1:] != (1, 8, 0x123456789ABC, 16, 0, n, 1):
            raise ValueError((x, trace))
    # Landing on the current instruction must still perform a real pop.
    run(exe, 0, target=32, flags=0xFFFFFFFF)
    for x in (0, 128):
        run(exe, x, readable=7, error="invalid data read")
        run(exe, x, target=2**47, error="BAD-RETURN-ADDRESS")
    run(exe, 0, status=1, error="stopped")
    run(exe, 0, status=2, error="stopped")
    run(exe, 2**63, fuel=31, error="fuel")
    print("Sail C: 21 successful runs and 7 expected failures")


if __name__ == "__main__":
    smoke(sys.argv[1])
