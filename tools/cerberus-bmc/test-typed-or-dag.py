#!/usr/bin/env python3
"""Controls on actual wire packets from a matched live replay."""

from collections import Counter
from pathlib import Path
import runpy
import sys

api = runpy.run_path(str(Path(__file__).with_name('check-typed-or-dag.py')))
read, compare = api['read'], api['compare']
need, check_packet, Arena = api['need'], api['check_packet'], api['Arena']


def replace(xs, i, x):
    return (*xs[:i], x, *xs[i+1:])


def tests(left, right):
    compare(left, right)
    rows = right[4][1:]
    roots = right[5][1:]

    def mutate(ref, node):
        i = int(ref)
        row = (ref, rows[i][1], node)
        return replace(right, 4, ('nodes', *replace(rows, i, row)))

    def reject(name, mutant, expected, *, well_typed=False):
        if well_typed:
            check_packet(mutant, '1', Arena())
        try:
            compare(left, mutant)
        except ValueError as err:
            need(expected in str(err), f'{name} rejected for the wrong reason: {err}')
        else:
            raise ValueError(f'{name}: accepted')
        print(f'{name}: rejected ({expected})')

    loaded = 'x' + b'Loaded_Int'.hex()
    dt = next(t for t in right[3][1:] if t[0] == loaded)
    f, g = dt[1][1], dt[2][1]
    need(f == ('x' + b'get_Int'.hex(), 'int') and f[0] == g[0] and f[1] != g[1],
         'expected repeated live accessor spelling with different sorts')
    ref, _, (_, _, args) = next(row for row in rows
        if row[2][:2] == ('app', ('access', loaded, '0', '0')))
    reject('repeated accessor, wrong constructor ordinal',
           mutate(ref, ('app', ('access', loaded, '1', '0'), args)), 'datatype role/profile mismatch')

    pnvi = 'x' + b'Ptr_PNVI'.hex()
    ref, _, (_, _, args) = next(row for row in rows if row[2][:2] == ('app', ('is', pnvi, '1')))
    reject('well-typed wrong PNVI recognizer', mutate(ref, ('app', ('is', pnvi, '2'), args)),
           'declaration manifest mismatch', well_typed=True)

    ref = right[-1][1]
    other = next(node for k, ty, node in rows if k != ref and ty == 'bool' and node[0] == 'app'
                 and node[1][0] == 'uf' and node[2] == ())
    reject('wrong Boolean tracker (also in wrapper)', mutate(ref, other), 'effective tracker mismatch',
           well_typed=True)

    refs = Counter((*roots, ref))
    for _, _, node in rows:
        if node[0] == 'app':
            refs.update(node[2])
    root = roots[94]
    _, key, siblings = rows[int(root)][2]
    i = next(i for i, r in enumerate(siblings) if siblings.count(r) == 1 and refs[r] > 1)
    reject('drop a non-duplicate disjunct', mutate(root, ('app', key, siblings[:i] + siblings[i+1:])),
           'not an OR permutation at slot 94', well_typed=True)
    replacement = next(r for r, ty, _ in rows[:int(root)] if ty == 'bool' and r not in siblings)
    reject('replace a non-duplicate disjunct', mutate(root, ('app', key, replace(siblings, i, replacement))),
           'not an OR permutation at slot 94', well_typed=True)
    reject('opaque fallback', mutate(root, ('opaque',)), 'unknown expression kind')
    reject('non-topological DAG', mutate(root, ('app', key, (*siblings, root))), 'forward/out-of-range')


if __name__ == '__main__':
    tests(*(read(Path(p)) for p in sys.argv[1:]))
