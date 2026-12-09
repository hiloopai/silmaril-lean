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
        status=0, fuel=32, error=None, with_of=False, edit_entry=False):
    code = image()
    if edit_entry:
        code = code[:3] + bytes([8]) + code[4:]
    args = (code.hex(), x, ax, target, flags, readable, status, fuel)
    proc = subprocess.run([exe], input=" ".join(map(str, args)), timeout=30,
                          text=True, capture_output=True, check=False)
    if error is not None:
        if proc.returncode != 1 or error not in proc.stderr:
            raise ValueError((args, proc.returncode, proc.stderr))
        return
    proc.check_returncode()
    if proc.stderr:
        raise ValueError(proc.stderr)
    trace, log = [], []
    for line in proc.stdout.splitlines():
        if ": R " in line:
            fields = line.replace(": R ", " ").split()
            log.append(tuple(int(v, 0) for v in fields))
            continue
        row = tuple(map(int, line.split()))
        pc, fetch, load = row[:3]
        expected = [(pc, i, 1, code[i]) for i in range(pc, pc + fetch)]
        expected += [(pc, 8 + i, 1, (target >> (8*i)) & 255) for i in range(load)]
        if len(row) != 9 or log != expected:
            raise ValueError(("read log", pc, log, expected))
        log.clear()
        trace.append(row if with_of else row[:-1])
    if log or not trace:
        raise ValueError("missing retirement")
    return trace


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
    # The C default clears undefined OF. P-code preserves OF here.
    if run(exe, 0, ax=0, flags=0x802, with_of=True)[-1][-3:] != (1, 1, 0):
        raise ValueError("OF example")
    if run(exe, 128, edit_entry=True)[-1][6] != 1:
        raise ValueError("entry shift edit")
    print("Sail C: 22 successful runs, a shift edit and 7 expected failures")


if __name__ == "__main__":
    smoke(sys.argv[1])
