"""Small unkeyed BLAKE3 implementation used by the standalone verifier."""

from __future__ import annotations

_IV = [0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F,
       0x9B05688C, 0x1F83D9AB, 0x5BE0CD19]
_PERM = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8]
_CHUNK_START, _CHUNK_END, _PARENT, _ROOT = 1, 2, 4, 8
_MASK32 = 0xFFFFFFFF


def _rotr(value: int, count: int) -> int:
    return ((value >> count) | (value << (32 - count))) & _MASK32


def _g(state: list[int], a: int, b: int, c: int, d: int, x: int, y: int) -> None:
    state[a] = (state[a] + state[b] + x) & _MASK32
    state[d] = _rotr(state[d] ^ state[a], 16)
    state[c] = (state[c] + state[d]) & _MASK32
    state[b] = _rotr(state[b] ^ state[c], 12)
    state[a] = (state[a] + state[b] + y) & _MASK32
    state[d] = _rotr(state[d] ^ state[a], 8)
    state[c] = (state[c] + state[d]) & _MASK32
    state[b] = _rotr(state[b] ^ state[c], 7)


def _compress(cv: list[int], block: bytes, counter: int, block_len: int, flags: int) -> list[int]:
    words = [int.from_bytes(block[4 * i:4 * i + 4], "little") for i in range(16)]
    state = cv[:] + _IV[:4] + [counter & _MASK32, (counter >> 32) & _MASK32,
                               block_len, flags]
    for round_no in range(7):
        _g(state, 0, 4, 8, 12, words[0], words[1])
        _g(state, 1, 5, 9, 13, words[2], words[3])
        _g(state, 2, 6, 10, 14, words[4], words[5])
        _g(state, 3, 7, 11, 15, words[6], words[7])
        _g(state, 0, 5, 10, 15, words[8], words[9])
        _g(state, 1, 6, 11, 12, words[10], words[11])
        _g(state, 2, 7, 8, 13, words[12], words[13])
        _g(state, 3, 4, 9, 14, words[14], words[15])
        if round_no < 6:
            words = [words[p] for p in _PERM]
    return [state[i] ^ state[i + 8] for i in range(8)]


def _chunk_cv(index: int, data: bytes, root: bool) -> list[int]:
    cv = _IV[:]
    blocks = [data[i:i + 64] for i in range(0, max(len(data), 1), 64)]
    for block_no, block in enumerate(blocks):
        flags = _CHUNK_START if block_no == 0 else 0
        if block_no == len(blocks) - 1:
            flags |= _CHUNK_END | (_ROOT if root else 0)
        cv = _compress(cv, block.ljust(64, b"\0"), 0 if (root and block_no == len(blocks) - 1) else index,
                       len(block), flags)
    return cv


def _parent_cv(left: list[int], right: list[int], root: bool) -> list[int]:
    block = b"".join(word.to_bytes(4, "little") for word in left + right)
    return _compress(_IV[:], block, 0, 64, _PARENT | (_ROOT if root else 0))


def _left_len(size: int) -> int:
    return 1 << ((size - 1).bit_length() - 1)


def _subtree_cv(cvs: list[list[int]]) -> list[int]:
    if len(cvs) == 1:
        return cvs[0]
    split = _left_len(len(cvs))
    return _parent_cv(_subtree_cv(cvs[:split]), _subtree_cv(cvs[split:]), False)


class _Hasher:
    def __init__(self) -> None:
        self._pending = bytearray()
        self._cvs: list[list[int]] = []
        self._last_chunk = b""

    def update(self, data: bytes) -> None:
        self._pending.extend(data)
        while len(self._pending) >= 1024:
            chunk = bytes(self._pending[:1024])
            del self._pending[:1024]
            self._cvs.append(_chunk_cv(len(self._cvs), chunk, False))
            self._last_chunk = chunk

    def digest(self) -> bytes:
        final = bytes(self._pending)
        if final or not self._cvs:
            self._last_chunk = final
            cvs = self._cvs + [_chunk_cv(len(self._cvs), final, False)]
        else:
            cvs = self._cvs
        if len(cvs) == 1:
            words = _chunk_cv(0, self._last_chunk, True)
        else:
            split = _left_len(len(cvs))
            words = _parent_cv(_subtree_cv(cvs[:split]), _subtree_cv(cvs[split:]), True)
        return b"".join(word.to_bytes(4, "little") for word in words)

    def hexdigest(self) -> str:
        return self.digest().hex()


def blake3(data: bytes = b"") -> _Hasher:
    hasher = _Hasher()
    hasher.update(data)
    return hasher
