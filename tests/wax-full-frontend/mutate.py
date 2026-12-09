"""Seeded token-level mutations of Wax sources: delete, duplicate, swap or insert a token.

usage: mutate.py LIST OUTDIR COUNT SEED
"""

import os
import random
import re
import sys

TOKEN = re.compile(
    r'"(?:[^"\\\n]|\\.)*"|//[^\n]*|/\*.*?\*/|[A-Za-z_][A-Za-z0-9_\']*|0x[0-9A-Fa-f_.pP+-]+'
    r"|[0-9][0-9_.eE+-]*|>>[su]=?|<<=?|[<>]=?[su]?|[=!]=|:=|::|->|=>|\.\.|\+\+|[-+*/%&|^]=?"
    r"|/[su]=?|%[su]=?|\S",
    re.S,
)
POOL = [
    "(", ")", "{", "}", "[", "]", ",", ";", ":", "=", ".", "..", "!", "?", "#", "&", "|", "'l",
    "as", "is", "on", "if", "else", "do", "loop", "while", "let", "br", "br_if", "return",
    "become", "try", "catch", "_", "x", "1", "+", "-", "*", "<", "==", ":=", "=>", "->", "@",
    "#[likely]", "#[if(a)]", "#[else]", "null", "fn", "type", "mut", "rec", "match", "dispatch",
    "throw", "descriptor", '"s"', "1.5", "i32", "&?t", "++",
]


def main(list_path, out, count, seed):
    rng = random.Random(seed)
    os.makedirs(out, exist_ok=True)
    with open(list_path, encoding="utf-8") as fh:
        files = sorted(line.strip() for line in fh if line.strip())
    made = 0
    while made < count:
        path = rng.choice(files)
        try:
            with open(path, encoding="utf-8") as fh:
                text = fh.read()
        except UnicodeDecodeError:
            continue
        spans = [m.span() for m in TOKEN.finditer(text) if not m.group().startswith(("//", "/*"))]
        if len(spans) < 2:
            continue
        i = rng.randrange(len(spans))
        a, b = spans[i]
        op = rng.randrange(4)
        if op == 0:
            new = text[:a] + text[b:]
        elif op == 1:
            new = text[:b] + " " + text[a:b] + text[b:]
        elif op == 2 and i + 1 < len(spans):
            c, d = spans[i + 1]
            new = text[:a] + text[c:d] + text[b:c] + text[a:b] + text[d:]
        else:
            new = text[:a] + rng.choice(POOL) + " " + text[a:]
        made += 1
        with open(os.path.join(out, f"m{seed}_{made:05d}.wax"), "w", encoding="utf-8") as fh:
            fh.write(new)
    print(made)


if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]))
