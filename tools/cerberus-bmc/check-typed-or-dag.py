#!/usr/bin/env python3
"""Strict diagnostic checker for the live typed-or-dag-v1 wire (not SMT-LIB)."""

from collections import Counter
from pathlib import Path
import argparse
import re
import sys

PIN = 'b3e11ea334e95359907d4abf9194f0e7fedc6c6a'
PREFIX = 1315
CHANGED = (94, 96, 103, 109, 141, 143, 147, 151, 153)


def need(condition, message):
    if not condition:
        raise ValueError(message)


def read(path):
    with path.open('rb') as stream:
        text = stream.read(2_000_001)
    need(len(text) <= 2_000_000, 'oversized DAG')
    stack = [[]]
    pos = 0
    for m in re.finditer(rb'[ \n\t]+|[()]|[a-zA-Z0-9-]+', text):
        need(pos == m.start(), 'unknown wire character')
        pos = m.end()
        token = m.group()
        if token == b'(':
            need(len(stack) < 32, 'excess nesting')
            stack.append([])
        elif token == b')':
            need(len(stack) > 1, 'unexpected close')
            row = tuple(stack.pop())
            stack[-1].append(row)
        elif not token.isspace():
            stack[-1].append(token.decode('ascii'))
    need(pos == len(text) and len(stack) == 1 and len(stack[0]) == 1, 'incomplete wire')
    return stack[0][0]


def word(x, regex):
    need(isinstance(x, str) and re.fullmatch(regex, x) is not None, f'invalid atom: {x!r}')
    return x


def nat(x):
    return int(word(x, r'0|[1-9][0-9]{0,6}'))


def symbol(x):
    return word(x, r'x(?:[0-9a-f]{2})+')


def seq(x):
    need(isinstance(x, tuple), 'expected a list')
    return x


def builtin(op, domain, result, actual):
    b, i = 'bool', 'int'
    if op in ('and', 'or'):
        return domain == (b, b) and result == b and len(actual) >= 2 and all(x == b for x in actual)
    if op in ('add', 'mul', 'sub'):
        return domain == (i, i) and result == i and len(actual) >= 2 and all(x == i for x in actual)
    if domain != actual:
        return False
    if op in ('true', 'false'):
        return domain == () and result == b
    if op == 'not':
        return domain == (b,) and result == b
    if op == 'implies':
        return domain == (b, b) and result == b
    if op in ('ge', 'gt', 'le', 'lt'):
        return domain == (i, i) and result == b
    if op == 'mod':
        return domain == (i, i) and result == i
    if op == 'eq':
        return len(domain) == 2 and domain[0] == domain[1] and result == b
    if op == 'ite':
        return domain == (b, result, result)
    if op == 'select':
        return len(domain) == 2 and domain[0] == ('array', domain[1], result)
    return False


class Arena:
    """Intern by full structural equality, never by a hash digest or input ID."""

    def __init__(self):
        self.refs = {}
        self.nodes = []

    def intern(self, key):
        if key not in self.refs:
            self.refs[key] = len(self.nodes)
            self.nodes.append(key)
        return self.refs[key]


def check_packet(packet, mode, arena):
    match packet:
        case ('typed-or-dag-v1', ('pin', pin), ('proof-mode', m), ('datatypes', *dts),
              ('nodes', *rows), ('assertions', *roots), ('tracker', tracker)) if pin == PIN and m == mode:
            pass
        case _:
            raise ValueError('header')
    names = [symbol(seq(t)[0]) for t in dts if seq(t)]
    need(len(names) == len(dts) and names == sorted(set(names)), 'datatype names/order')
    known = set(names)

    def sort(t):
        match t:
            case 'bool' | 'int':
                pass
            case ('dt', name) if symbol(name) in known:
                pass
            case ('array', domain, result):
                sort(domain)
                sort(result)
            case _:
                raise ValueError(f'unsupported sort {t!r}')
        return t

    decls = {}
    for name, *ctors in dts:
        need(ctors, 'empty datatype')
        ty = ('dt', name)
        for index, ctor in enumerate(ctors):
            need(seq(ctor), 'empty constructor')
            c, *fields = ctor
            symbol(c)
            ts = []
            ci = str(index)
            for fi, field in enumerate(fields):
                need(len(seq(field)) == 2, 'bad field')
                accessor, result = field
                symbol(accessor)  # Retained in manifest, never used as an identity key.
                ts.append(sort(result))
                decls[('access', name, ci, str(fi))] = ((ty,), result)
            decls[('ctor', name, ci)] = (tuple(ts), ty)
            decls[('is', name, ci)] = ((ty,), 'bool')

    live_decls = set()
    types, edges, local = [], [], []
    for index, row in enumerate(rows):
        need(len(seq(row)) == 3, 'bad node row')
        ref, ty, node = row
        need(nat(ref) == index, 'non-dense node table')
        sort(ty)
        match node:
            case ('int-lit', n):
                need(ty == 'int', 'integer literal sort')
                word(n, r'0|-?[1-9][0-9]{0,511}')
                key, kids = node, ()
            case ('app', key, args):
                kids = tuple(map(nat, seq(args)))
                need(all(k < index for k in kids), 'forward/out-of-range reference')
                actual = tuple(types[k] for k in kids)
                match key:
                    case ('uf', name, domain, result):
                        symbol(name)
                        need(actual == seq(domain) and ty == result, 'UF profile mismatch')
                    case ('op', op, domain, result):
                        need(result == ty and builtin(op, seq(domain), result, actual),
                             f'slot-independent builtin profile mismatch at node {index}: {op}')
                    case ('ctor' | 'is' | 'access', *_):
                        need(decls.get(key) == (actual, ty), f'datatype role/profile mismatch at node {index}')
                    case _:
                        raise ValueError('unknown application kind')
                live_decls.add(key)
            case _:
                raise ValueError('unknown expression kind')
        types.append(ty)
        edges.append(kids)
        local.append(arena.intern((ty, key, tuple(local[k] for k in kids))))

    queue = tuple(map(nat, roots))
    t = nat(tracker)
    need(len(queue) == PREFIX + 1 and all(r < len(local) and types[r] == 'bool' for r in queue),
         'ordered Boolean queue')
    need(t < len(local) and types[t] == 'bool', 'tracker reference/sort')
    track = arena.nodes[local[t]]
    need(track[1][0] == 'uf' and track[2] == (), 'tracker is not a Boolean constant')
    q = tuple(local[r] for r in queue)
    wrap = arena.nodes[q[-1]]
    need(wrap[1] == ('op', 'implies', ('bool', 'bool'), 'bool') and wrap[2][0] == local[t],
         'tracker is not the installed wrapper operand')
    reached, todo = set(), [*queue, t]
    while todo:
        r = todo.pop()
        if r not in reached:
            reached.add(r)
            todo.extend(edges[r])
    need(len(reached) == len(rows), 'unreachable nodes')
    return dts, live_decls, q, local[t]


def compare(left, right):
    arena = Arena()
    d1, sig1, q1, t1 = check_packet(left, '0', arena)
    d2, sig2, q2, t2 = check_packet(right, '1', arena)
    need(t1 == t2, 'effective tracker mismatch')
    need(d1 == d2 and sig1 == sig2, 'declaration manifest mismatch')
    need(q1[-1] == q2[-1], 'installed wrapper differs')
    changed = []
    or_key = ('op', 'or', ('bool', 'bool'), 'bool')
    for i, (x, y) in enumerate(zip(q1, q2)):
        if x != y:
            _, d, xs = arena.nodes[x]
            _, e, ys = arena.nodes[y]
            need(d == e == or_key and Counter(xs) == Counter(ys), f'not an OR permutation at slot {i}')
            changed.append(i)
    need(tuple(changed) == CHANGED, f'unexpected set of changed slots: {changed}')
    return changed


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('disabled', type=Path)
    p.add_argument('enabled', type=Path)
    args = p.parse_args()
    try:
        changed = compare(read(args.disabled), read(args.enabled))
    except ValueError as err:
        sys.exit(f'reject: {err}')
    print(f'{PREFIX + 1 - len(changed)} identical typed slots, identical tracker; OR permutations at {changed}')


if __name__ == '__main__':
    main()
