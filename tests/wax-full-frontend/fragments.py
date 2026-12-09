"""Seeded lexical fragments: short byte strings built from Wax's lexical alphabet, placed bare
or inside a string, a block comment, an expression or a character literal.

usage: fragments.py OUTDIR COUNT SEED
"""

import os
import random
import sys

PIECES = [
    b"0x", b"1", b"9", b"_", b".", b"e", b"E", b"p", b"+", b"-", b"nan", b"nan:0x", b"inf", b"a",
    b"br_if", b"br", b"/", b"s", b"u", b"=", b">", b"<", b">>", b"%", b"*", b"/*", b"*/", b"//",
    b"\n", b"\r", b"\t", b" ", b"'", b'"', b"\\", b"\\x", b"\\u{", b"}", b"{", b"7f", b"d800",
    b"110000", b"\\n", b"\\'", b"#", b"!", b"&", b"|", b"^", b":", b"::", b":=", b"@", b"\x00",
    "é".encode(), "́".encode(), "😀".encode(), "﻿".encode(),
    b"\xc0\x80", b"\xed\xa0\x80", b"\xf4\x90\x80\x80", b"\xe2\x82", b"\x80", b"\xff",
]
CONTEXTS = [
    (b"", b""),
    (b'fn f() { "', b'"; }'),
    (b"/* ", b" */"),
    (b"fn f() { x = ", b"; }"),
    (b"fn f() { x = '", b"'; }"),
]


def main(out, count, seed):
    rng = random.Random(seed)
    os.makedirs(out, exist_ok=True)
    for n in range(count):
        frag = b"".join(rng.choice(PIECES) for _ in range(rng.randint(1, 6)))
        pre, post = CONTEXTS[n % len(CONTEXTS)]
        with open(os.path.join(out, f"f{seed}_{n:05d}.wax"), "wb") as fh:
            fh.write(pre + frag + post)
    print(count)


if __name__ == "__main__":
    main(sys.argv[1], int(sys.argv[2]), int(sys.argv[3]))
