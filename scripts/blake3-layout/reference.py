"""Unkeyed BLAKE3 chaining values as packed integers, for emitting certificate literals.

The Lean kernel re-checks every value this module produces, so it is not trusted. Outputs are
packed like `Swar.parentNat`: word `i` of the chaining value at bits `[32 i, 32 i + 32)`.
"""

from __future__ import annotations

IV = (0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A,
      0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19)
PERM = (2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8)
CHUNK_START, CHUNK_END, PARENT, ROOT = 1, 2, 4, 8
M = 0xFFFFFFFF
CHUNK = 1024


def _g(s: list[int], a: int, b: int, c: int, d: int, x: int, y: int) -> None:
    s[a] = (s[a] + s[b] + x) & M
    v = s[d] ^ s[a]; s[d] = ((v >> 16) | (v << 16)) & M
    s[c] = (s[c] + s[d]) & M
    v = s[b] ^ s[c]; s[b] = ((v >> 12) | (v << 20)) & M
    s[a] = (s[a] + s[b] + y) & M
    v = s[d] ^ s[a]; s[d] = ((v >> 8) | (v << 24)) & M
    s[c] = (s[c] + s[d]) & M
    v = s[b] ^ s[c]; s[b] = ((v >> 7) | (v << 25)) & M


def compress(cv: tuple[int, ...], block: bytes, counter: int, length: int, flags: int) -> tuple[int, ...]:
    m = [int.from_bytes(block[4 * i:4 * i + 4], "little") for i in range(16)]
    s = list(cv) + list(IV[:4]) + [counter & M, (counter >> 32) & M, length, flags]
    for r in range(7):
        _g(s, 0, 4, 8, 12, m[0], m[1]); _g(s, 1, 5, 9, 13, m[2], m[3])
        _g(s, 2, 6, 10, 14, m[4], m[5]); _g(s, 3, 7, 11, 15, m[6], m[7])
        _g(s, 0, 5, 10, 15, m[8], m[9]); _g(s, 1, 6, 11, 12, m[10], m[11])
        _g(s, 2, 7, 8, 13, m[12], m[13]); _g(s, 3, 4, 9, 14, m[14], m[15])
        if r < 6:
            m = [m[p] for p in PERM]
    return tuple(s[i] ^ s[i + 8] for i in range(8))


def pack(cv: tuple[int, ...]) -> int:
    return sum(w << (32 * i) for i, w in enumerate(cv))


def unpack(v: int) -> tuple[int, ...]:
    return tuple((v >> (32 * i)) & M for i in range(8))


def chunk_output(index: int, data: bytes, root: bool) -> int:
    """Chaining value (or ROOT output, counter 0) of chunk `index` holding `data` (≤ 1024 bytes)."""
    cv = IV
    blocks = max(1, (len(data) + 63) // 64)
    for b in range(blocks):
        block = data[64 * b:64 * b + 64]
        flags = (CHUNK_START if b == 0 else 0) | (CHUNK_END if b == blocks - 1 else 0)
        last_root = root and b == blocks - 1
        cv = compress(cv, block.ljust(64, b"\0"), 0 if last_root else index, len(block),
                      flags | (ROOT if last_root else 0))
    return pack(cv)


def parent_output(left: int, right: int, root: bool) -> int:
    block = left.to_bytes(32, "little") + right.to_bytes(32, "little")
    return pack(compress(IV, block, 0, 64, PARENT | (ROOT if root else 0)))


def left_leaves(n: int) -> int:
    return 1 << ((n - 1).bit_length() - 1)


class Tree:
    """Chunk chaining values of one message and left-balanced subtree outputs over them."""

    def __init__(self, data: bytes):
        self.size = len(data)
        self.count = max(1, (len(data) + CHUNK - 1) // CHUNK)
        self.data = data
        self.cvs = [chunk_output(i, data[CHUNK * i:CHUNK * i + CHUNK], False) for i in range(self.count)]

    def output(self, lo: int, hi: int, root: bool = False) -> int:
        """Output of the subtree over chunks `[lo, hi)` (a node of the chunk tree)."""
        if hi - lo == 1:
            if root:
                return chunk_output(lo, self.data[CHUNK * lo:CHUNK * lo + CHUNK], True)
            return self.cvs[lo]
        mid = lo + left_leaves(hi - lo)
        return parent_output(self.output(lo, mid), self.output(mid, hi), root)

    def digest(self) -> bytes:
        return self.output(0, self.count, True).to_bytes(32, "little")


def selftest() -> None:
    """Official vectors (input byte `i` is `i % 251`)."""
    vectors = {
        0: "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262",
        1: "2d3adedff11b61f14c886e35afa036736dcd87a74d27b5c1510225d0f592e213",
        1024: "42214739f095a406f3fc83deb889744ac00df831c10daa55189b5d121c855af7",
        1025: "d00278ae47eb27b34faecf67b4fe263f82d5412916c1ffd97c8cb7fb814b8444",
    }
    for size in (0, 1, 1024, 1025):
        data = bytes(i % 251 for i in range(size))
        got = Tree(data).digest().hex()
        if got != vectors[size]:
            raise AssertionError(f"BLAKE3 self-test failed at {size} bytes: {got}")


if __name__ == "__main__":
    selftest()
    print("ok")
