#!/usr/bin/env python3
"""Print the golden function bodies of a reference Wax binary.

Usage: golden.py WAX WASM_TOOLS FIXTURE.wat [--module]

Compiles FIXTURE.wat with the reference compiler (`WAX`, release v0.3.0,
`-X custom-descriptors --validate`), validates it with `WASM_TOOLS validate
--features all`, and prints, for each defined function, its name and the hex of
its instruction bytes (after the locals, without the final `end`), then the
`metadata.code.branch_hint` entries (function index, offset, payload). The Lean
test `Silmaril.Wasm.Wax.Full.Compile.Binary.Tests` checks the encoder against
these lines. With `--module`, prints the hex of the whole binary instead (the
compact-import-section feature is enabled as well).
"""
import subprocess
import sys
import tempfile


def leb(b, i):
    r = s = 0
    while True:
        x = b[i]
        i += 1
        r |= (x & 0x7F) << s
        s += 7
        if x < 0x80:
            return r, i


def sections(b):
    assert b[:8] == b"\0asm\1\0\0\0"
    i = 8
    while i < len(b):
        sid = b[i]
        n, j = leb(b, i + 1)
        yield sid, b[j:j + n]
        i = j + n


def name_of(p, i):
    n, i = leb(p, i)
    return p[i:i + n].decode(), i + n


def main():
    wax, wasm_tools, fixture = sys.argv[1:4]
    whole = sys.argv[4:] == ["--module"]
    features = ["-X", "custom-descriptors"]
    if whole:
        features += ["-X", "compact-import-section"]
    with tempfile.TemporaryDirectory() as d:
        out = d + "/out.wasm"
        subprocess.run([wax, *features, "--validate", fixture, "-o", out],
                       check=True, capture_output=True)
        subprocess.run([wasm_tools, "validate", "--features", "all", out], check=True)
        b = open(out, "rb").read()
    if whole:
        print(b.hex())
        return
    imported = 0
    names = {}
    bodies = []
    hints = []
    for sid, p in sections(b):
        if sid == 10:
            n, i = leb(p, 0)
            for _ in range(n):
                size, i = leb(p, i)
                body = p[i:i + size]
                i += size
                groups, j = leb(body, 0)
                for _ in range(groups):
                    _, j = leb(body, j)
                    j += 1  # value types used here are single-byte
                assert body[-1] == 0x0B
                bodies.append((j, body[j:-1]))
        elif sid == 0:
            nm, i = name_of(p, 0)
            if nm == "name":
                while i < len(p):
                    sub = p[i]
                    size, i = leb(p, i + 1)
                    if sub == 1:
                        k, j = leb(p, i)
                        for _ in range(k):
                            idx, j = leb(p, j)
                            names[idx], j = name_of(p, j)
                    i += size
            elif nm == "metadata.code.branch_hint":
                k, i = leb(p, i)
                for _ in range(k):
                    f, i = leb(p, i)
                    m, i = leb(p, i)
                    for _ in range(m):
                        off, i = leb(p, i)
                        size, i = leb(p, i)
                        hints.append((f, off, p[i:i + size].hex()))
                        i += size
    for k, (start, body) in enumerate(bodies):
        print(f"{names.get(imported + k, imported + k)} {start} {body.hex()}")
    for f, off, payload in hints:
        print(f"hint {f} {off} {payload}")


if __name__ == "__main__":
    main()
