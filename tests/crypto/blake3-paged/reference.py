#!/usr/bin/env python3
"""Fixtures and an independent reference for `blake3_pages_def`.

    python3 -I tests/crypto/blake3-paged/reference.py write   # (re)write the fixtures
    python3 -I tests/crypto/blake3-paged/reference.py check   # fixtures match the generator
    python3 -I tests/crypto/blake3-paged/reference.py show FILE...
    python3 -I tests/crypto/blake3-paged/reference.py pins    # every pin matches its file

`pins` closes the gap Lake leaves: Lake does not track the files `blake3_pages_def` reads, so a
changed file does not rebuild (or invalidate the cache of) the module that pins it. `pins` reads
every `blake3_pages_def … from_file "path" blake3 "hex"` under `Silmaril/` (outside
`#guard_msgs`), resolves the path as the command does, and recomputes the digest.

`show` prints, for any file: its length, page count, chunk count, every non-root chunk chaining
value as the little-endian `O256` value `Silmaril.Crypto.Blake3.Paged.leafCV` produces, and the
BLAKE3 digest (the hex `b3sum` prints). It is a plain BLAKE3 implementation written from the
specification, independent of the Lean code. `selftest` checks it against the official vectors.
"""

import pathlib
import re
import sys

HERE = pathlib.Path(__file__).resolve().parent

IV = [0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19]
PERM = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8]
CHUNK_START, CHUNK_END, PARENT, ROOT = 1, 2, 4, 8
M32 = 0xFFFFFFFF


def rotr(x, n):
    return ((x >> n) | (x << (32 - n))) & M32


def g(s, a, b, c, d, x, y):
    s[a] = (s[a] + s[b] + x) & M32
    s[d] = rotr(s[d] ^ s[a], 16)
    s[c] = (s[c] + s[d]) & M32
    s[b] = rotr(s[b] ^ s[c], 12)
    s[a] = (s[a] + s[b] + y) & M32
    s[d] = rotr(s[d] ^ s[a], 8)
    s[c] = (s[c] + s[d]) & M32
    s[b] = rotr(s[b] ^ s[c], 7)


def compress(cv, block, counter, block_len, flags):
    m = [int.from_bytes(block[4 * i:4 * i + 4], "little") for i in range(16)]
    s = cv[:] + IV[:4] + [counter & M32, (counter >> 32) & M32, block_len, flags]
    for r in range(7):
        g(s, 0, 4, 8, 12, m[0], m[1]); g(s, 1, 5, 9, 13, m[2], m[3])
        g(s, 2, 6, 10, 14, m[4], m[5]); g(s, 3, 7, 11, 15, m[6], m[7])
        g(s, 0, 5, 10, 15, m[8], m[9]); g(s, 1, 6, 11, 12, m[10], m[11])
        g(s, 2, 7, 8, 13, m[12], m[13]); g(s, 3, 4, 9, 14, m[14], m[15])
        if r < 6:
            m = [m[p] for p in PERM]
    return [s[i] ^ s[i + 8] for i in range(8)]


def chunk_output(index, data, root):
    cv = IV[:]
    blocks = [data[i:i + 64] for i in range(0, max(len(data), 1), 64)] or [b""]
    for k, blk in enumerate(blocks):
        flags = (CHUNK_START if k == 0 else 0)
        last = k == len(blocks) - 1
        if last:
            flags |= CHUNK_END | (ROOT if root else 0)
        cv = compress(cv, blk.ljust(64, b"\0"), 0 if (root and last) else index, len(blk), flags)
    return cv


def parent_output(left, right, root):
    block = b"".join(w.to_bytes(4, "little") for w in left + right)
    return compress(IV[:], block, 0, 64, PARENT | (ROOT if root else 0))


def left_len(n):
    return 1 << ((n - 1).bit_length() - 1)


def chunks(data):
    return [data[i:i + 1024] for i in range(0, len(data), 1024)] or [b""]


def subtree_cv(cs, first):
    if len(cs) == 1:
        return chunk_output(first, cs[0], False)
    p = left_len(len(cs))
    return parent_output(subtree_cv(cs[:p], first), subtree_cv(cs[p:], first + p), False)


def blake3(data):
    cs = chunks(data)
    if len(cs) == 1:
        out = chunk_output(0, cs[0], True)
    else:
        p = left_len(len(cs))
        out = parent_output(subtree_cv(cs[:p], 0), subtree_cv(cs[p:], p), True)
    return b"".join(w.to_bytes(4, "little") for w in out)


def o256(words):
    return sum(w << (32 * i) for i, w in enumerate(words))


def selftest():
    # Official test vectors: input byte i is i % 251.
    vectors = {
        0: "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262",
        1: "2d3adedff11b61f14c886e35afa036736dcd87a74d27b5c1510225d0f592e213",
        1023: "10108970eeda3eb932baac1428c7a2163b0e924c9a9e25b35bba72b28f70bd11",
        1024: "42214739f095a406f3fc83deb889744ac00df831c10daa55189b5d121c855af7",
        1025: "d00278ae47eb27b34faecf67b4fe263f82d5412916c1ffd97c8cb7fb814b8444",
        2049: "5f4d72f40d7a5f82b15ca2b2e44b1de3c2ef86c426c95c1af0b6879522563030",
        4097: "9b4052b38f1c5fc8b1f9ff7ac7b27cd242487b3d890d15c96a1c25b8aa0fb995",
        5121: "628bd2cb2004694adaab7bbd778a25df25c47b9d4155a55f8fbd79f2fe154cff",
    }
    for n, want in vectors.items():
        got = blake3(bytes(i % 251 for i in range(n))).hex()
        assert got == want, (n, got, want)


# Deterministic fixtures: byte i of each is (31 i + 7) mod 251, except `z3000`, which ends in 200
# zero bytes (trailing zeros are data, not padding).
FIXTURES = {
    "p0": 0,
    "p1": 1,
    "p1024": 1024,
    "p1025": 1025,
    "p4096": 4096,
    "p5000": 5000,
    "z3000": 3000,
}


def fixture(name):
    n = FIXTURES[name]
    data = bytearray((31 * i + 7) % 251 for i in range(n))
    if name.startswith("z"):
        data[-200:] = bytes(200)
    return bytes(data)


def show(path):
    data = pathlib.Path(path).read_bytes()
    cs = chunks(data)
    print(f"{path}: len {len(data)}, pages {(len(data) + 4095) // 4096}, chunks {len(cs)}")
    for j, c in enumerate(cs):
        print(f"  cv_{j} 0x{o256(chunk_output(j, c, False)):064x}")
    print(f"  blake3 {blake3(data).hex()}")


PIN = re.compile(r'^(#guard_msgs[^\n]*\n)?blake3_pages_def\s+\S+\s+from_file\s+"([^"]+)"'
                 r'(?:\s+blake3\s+"([0-9a-fA-F]+)")?', re.M)


def pins():
    return check_pins(sorted((HERE.parents[2] / "Silmaril").rglob("*.lean")))


def check_pins(files):
    root = HERE.parents[2]
    bad = 0
    for lean in files:
        text = lean.read_text()
        if "blake3_pages_def" not in text:
            continue
        for m in PIN.finditer(text):
            if m.group(1):
                continue
            rel, pin = m.group(2), m.group(3)
            where = f"{lean.relative_to(root)}: {rel}"
            if pin is None:
                print(f"error: {where} is not pinned", file=sys.stderr); bad = 1; continue
            path = (lean.parent / rel).resolve()
            if not path.is_file():
                print(f"error: {where} is missing", file=sys.stderr); bad = 1; continue
            got = blake3(path.read_bytes()).hex()
            if got != pin.lower():
                print(f"error: {where} hashes to {got}, not the pinned {pin}", file=sys.stderr); bad = 1
    return bad


def main(argv):
    selftest()
    cmd = argv[1] if len(argv) > 1 else "check"
    if cmd == "selftest":
        return 0
    if cmd == "pins":
        return pins()
    if cmd == "show":
        for p in argv[2:]:
            show(p)
        return 0
    bad = 0
    for name in FIXTURES:
        path = HERE / f"{name}.bin"
        if cmd == "write":
            path.write_bytes(fixture(name))
        elif not path.exists() or path.read_bytes() != fixture(name):
            print(f"error: {path} differs from the generator", file=sys.stderr)
            bad = 1
    return bad


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
