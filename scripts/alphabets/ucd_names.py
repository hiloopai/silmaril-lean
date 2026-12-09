#!/usr/bin/env python3
"""Check the code-point comments of the hand-written alphabet data.

Data lines in `Silmaril/Formats/Alphabets/**/*.lean` that end in a comment such as

    'ɹ', -- U+0279 LATIN SMALL LETTER TURNED R
    "V̰", -- U+0056 U+0330 LATIN CAPITAL LETTER V + COMBINING TILDE BELOW (creaky voice)

are checked in two ways. The first Lean character or string literal on the line must
spell exactly the listed code points. Each name, separated by ` + `, must equal the
Unicode character name in UCD 17.0.0 `UnicodeData.txt`. An optional parenthesized
description may follow the names.

    python3 -I scripts/alphabets/ucd_names.py UnicodeData.txt

The UCD file is pinned by SHA-256. Download it from
https://www.unicode.org/Public/17.0.0/ucd/UnicodeData.txt .
"""

import hashlib
import pathlib
import re
import sys

UCD_SHA256 = "2e1efc1dcb59c575eedf5ccae60f95229f706ee6d031835247d843c11d96470c"
ROOT = pathlib.Path(__file__).resolve().parents[2] / "Silmaril/Formats/Alphabets"

LINE = re.compile(r"""^\s*[⟨(]?.*?(?P<lit>'(?:\\u[0-9A-Fa-f]{4}|\\.|[^'\\])'|"(?:\\.|[^"\\])*")"""
                  r""".*?--\s*(?P<cps>(?:U\+[0-9A-F]{4,6}\s+)+)(?P<names>.*)$""")


def lean_literal(lit):
    body = lit[1:-1]
    out, i = [], 0
    while i < len(body):
        if body[i] == "\\":
            if body[i + 1] == "u":
                out.append(chr(int(body[i + 2:i + 6], 16)))
                i += 6
            else:
                out.append({"n": "\n", "t": "\t"}.get(body[i + 1], body[i + 1]))
                i += 2
        else:
            out.append(body[i])
            i += 1
    return "".join(out)


def main(argv):
    if len(argv) != 2:
        raise SystemExit(__doc__)
    data = pathlib.Path(argv[1]).read_bytes()
    if hashlib.sha256(data).hexdigest() != UCD_SHA256:
        raise SystemExit("UnicodeData.txt is not the pinned UCD 17.0.0 file")
    names = {}
    for line in data.decode().splitlines():
        fields = line.split(";")
        names[int(fields[0], 16)] = fields[1]
    errors, checked = 0, 0
    for path in sorted(ROOT.rglob("*.lean")):
        for n, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
            m = LINE.match(line)
            if not m:
                continue
            checked += 1
            cps = [int(x[2:], 16) for x in m.group("cps").split()]
            text = lean_literal(m.group("lit"))
            want = re.sub(r"\s*\([^()]*\)\s*$", "", m.group("names")).strip().split(" + ")
            got = [names.get(cp, "<unassigned>") for cp in cps]
            if [ord(c) for c in text] != cps:
                print(f"{path}:{n}: literal {text!r} is not {m.group('cps').strip()}")
                errors += 1
            elif want != got:
                print(f"{path}:{n}: names {want} differ from UCD {got}")
                errors += 1
    print(f"checked {checked} data lines, {errors} errors")
    raise SystemExit(1 if errors or checked == 0 else 0)


if __name__ == "__main__":
    main(sys.argv)
