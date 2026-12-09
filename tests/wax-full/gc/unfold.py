"""Print each function of a folded WAT file as one line of unfolded instructions.

Usage: python3 -I unfold.py file.wat
Each line is `name: instr; instr; ...`, operands before their operator, the form
`Lower.GC.Tests` compares against.
"""
import re
import sys


def tokens(s):
    return re.findall(r'\(|\)|"[^"]*"|[^\s()]+', s)


def parse(ts, i=0):
    out = []
    while i < len(ts):
        t = ts[i]
        if t == '(':
            sub, i = parse(ts, i + 1)
            out.append(sub)
        elif t == ')':
            return out, i + 1
        else:
            out.append(t)
            i += 1
    return out, i


def show(x):
    return x if isinstance(x, str) else '(' + ' '.join(show(y) for y in x) + ')'


def unfold(e):
    op, rest = e[0], e[1:]
    imms = [show(r) for r in rest if isinstance(r, str) or r[0] in ('ref', 'type')]
    args = [r for r in rest if not isinstance(r, str) and r[0] not in ('ref', 'type')]
    return [i for a in args for i in unfold(a)] + [' '.join([op] + imms)]


def main(path):
    forms, _ = parse(tokens(open(path).read()))
    for f in forms:
        if f[0] != 'func':
            continue
        name = f[1]
        body = [x for x in f[2:] if isinstance(x, str) or x[0] not in ('param', 'result', 'local', 'export')]
        print(name + ': ' + '; '.join(i for b in body for i in unfold(b)))


if __name__ == '__main__':
    main(sys.argv[1])
