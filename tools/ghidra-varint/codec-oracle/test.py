"""Concrete runner controls. Every successful case checks the entire ordinary RAM."""
import hashlib
from pathlib import Path
import subprocess
import sys

IMAGE = bytes.fromhex((Path(__file__).parents[1] / "codec/codec.hex").read_text())
DIGEST = "160d859e26b32a4ae9ccad2024703abcbcb25391b0a8a1f2ba99cc16c58fed81"
PUT1 = [192, 196, 248, 251, 256]
PUT2 = [192, 196, 198, 205, 216, 219, 222, 226, 230, 233, 235, 240]
GET1 = [272, 276, 279, 284, 286, 543, 546, 548]
GET2 = [272, 276, 279, 284, 286, 292, 296, 299, 301, 552, 555, 560, 562, 567, 570, 572]


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def call(exe, get, x=0, a=165, b=165, fuel=16, missing=80, error=None):
    args = [int(get), x, a, b, fuel, missing]
    proc = subprocess.run([exe], text=True, capture_output=True,
                          input=IMAGE.hex() + "\n" + " ".join(map(str, args)))
    if error:
        require(proc.returncode == 1 and proc.stderr.strip() == error, (args, proc.stderr))
        return
    require(proc.returncode == 0, (args, proc.stderr))
    ram = bytearray([165] * 80)
    ram[16:18] = [a, b]
    ram[72:80] = (4096).to_bytes(8, "little")
    if get:
        n = 1 if a < 128 else 2
        path = GET1 if n == 1 else GET2
        ops = [("r", 16, a)] + ([("r", 17, b)] if n == 2 else [])
        v = a if n == 1 else (a - 128) * 128 + b
        ops += [("w", 32+i, byte) for i, byte in enumerate(v.to_bytes(8, "little"))]
    else:
        n = 1 if x < 128 else 2
        path = PUT1 if n == 1 else PUT2
        ops = [("w", 16, x)] if n == 1 else [("w", 17, x % 128), ("w", 16, 128 + x // 128)]
    ops += [("r", i, ram[i]) for i in range(72, 80)]
    for kind, addr, value in ops:
        if kind == "w":
            ram[addr] = value
    *steps, ret, final = proc.stdout.splitlines()
    pcs = [int(line.split()[1]) for line in steps if line.startswith("p ")]
    actual = [line for line in steps if not line.startswith(("p ", "0x"))]
    require(pcs == path and ret == f"ok {n}", (args, pcs, ret))
    require(actual == [f"{k} {p} {v}" for k, p, v in ops], (args, actual))
    require(bytes.fromhex(final) == ram, (args, "final RAM"))


def check(exe):
    require(hashlib.sha256(IMAGE).hexdigest() == DIGEST, "codec image")
    for x in [0, 1, 127, 128, 129, 8192, 16383]:
        call(exe, False, x)
    for a, b in [(0, 255), (127, 128), (128, 0), (128, 127), (129, 0), (255, 127)]:
        call(exe, True, a=a, b=b)
    call(exe, True, a=128, missing=17, error="pc=292 read")
    call(exe, False, 128, missing=79, error="pc=240 read")
    call(exe, False, 128, fuel=11, error="pc=235 fuel")
    call(exe, True, a=128, b=0, fuel=15, error="pc=570 fuel")
    print("Sail x86 codec: 13 RET paths, 4 rejection controls passed")


if __name__ == "__main__":
    check(sys.argv[1])
