#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Pinned integer-guard while loops, live guards and mixed-loop exits."""

import argparse
import json
from pathlib import Path
import runpy
import sys

ROOT = Path(__file__).resolve().parents[1]
PEER = runpy.run_path(str(ROOT / 'scripts/check-python-bounded-tuple-for.py'))
PINS = {
    'testwhile1.py': 'b77ec2d4138e67a92450d1098eae22154eef1e62993e8bb78478cc27cc1023e9',
    'testwhile2.py': '9ba83d9f0e38d8a4981d185264122c896016ba2ee00493cd8fb43a31b31a8f3a',
    'testwhile3.py': 'b2b8a59ad5b380070faa2bcdb01e04e4f891e8b543a743e0fbee9b94d1a02a3f',
    'testwhile4.py': '462f04b8b0c1979712e5ae1ff7aab19c6dced39d4c7b9a97206c0b901381c406',
}
CONTROLS = {
    'skip_when_false': 'x=0\nwhile x > 0:\n    x=missing\nelse:\n    z=6\n',
    'live_rhs': 'x=4\ny=0\nwhile x > y:\n    y=y+2\nelse:\n    z=y\n',
    'negative_threshold': 'x=3\nwhile x > -1:\n    x=x-1\nelse:\n    z=x\n',
    'mixed_outer_while_continue': 'x=2\nwhile x > 0:\n    x=x-1\n    for y in ():\n        pass\n    else:\n        continue\n    z=missing\nelse:\n    z=x\n',
    'mixed_inner_while_break': 'for x in (1,2):\n    y=3\n    while y > x:\n        y=y-1\n        break\n    else:\n        y=missing\nelse:\n    z=x+y\n',
    'mixed_inner_tuple_break': 'x=2\nwhile x > 0:\n    x=x-1\n    for y in (1,2):\n        break\n    else:\n        y=missing\nelse:\n    z=x+y\n',
    'guard_rechecks_after_body': 'x=1\nwhile 1 // x > 0:\n    x=x-1\nelse:\n    marker=7\ntail=9\n',
    'guard_lhs_first': 'while missing_left > missing_right:\n    pass\n',
    'guard_rhs_before_tag_check': 'x=None\nwhile x > missing_right:\n    pass\n',
    'subtract_lhs_first': 'x=1\nz=7\nwhile x > 0:\n    z=missing_left-missing_right\n',
    'subtract_rhs_before_tag_check': 'x=1\ny=None\nz=7\nwhile x > 0:\n    z=y-missing_right\n',
    'refuse_subtract_wrong_tag': 'x=1\ny=None\nz=7\nwhile x > 0:\n    z=y-1\n',
    'refuse_runtime_tag': 'x=None\nwhile x > 0:\n    pass\n',
    'cutoff_after_store': 'x=2\nz=0\nwhile x > 0:\n    x=x-1\n    z=z+1\nelse:\n    marker=7\ntail=9\n',
    'refuse_constant_guard': 'while True:\n    break\n',
    'refuse_protected_exit': 'x=2\nwhile x > 0:\n    try:\n        break\n    finally:\n        x=x-1\n',
    'refuse_linked_frame': 'def f():\n    x=2\n    while x > 0:\n        x=x-1\n',
    'refuse_iteration_depth': 'x=1\nwhile x > 0:\n    for y in (0,):\n        for z in (0,):\n            pass\n    x=x-1\n',
}
SPECIAL = ('cutoff_after_store', 'guard_rechecks_after_body', 'refuse_subtract_wrong_tag',
           'refuse_linked_frame', 'refuse_constant_guard')


def check(report):
    PEER['check']({**report, 'lean': {k: v for k, v in report['lean'].items() if k not in SPECIAL}})
    lean, stock = report['lean'], report['cpython']
    for tag in SPECIAL:
        row = lean[tag]
        if tag == 'refuse_linked_frame':
            assert 'bodyShape' in row['compiler'] and stock[tag]['error'] is None, tag
            continue
        reached = row['ordinary']
        assert reached == row['finite'] and row['prefix_parity'], tag
        assert not reached['enters'] and not row['receipts'], tag
        assert reached['heap'] == row['heap'] == {'cells': [37], 'writes': []}, tag
        assert reached['globals'] == stock[tag]['globals'], tag
        if tag == 'cutoff_after_store':
            assert stock[tag]['error'] is None and reached['completion'].endswith('.normal'), tag
            assert 'tupleForFuelExhausted' in row['seeded'], tag
            assert row['globals'] == dict(x=1, y=None, z=0, marker=None, tail=None), tag
            assert row['ordinary_at_4'] == dict(live=True, heap=row['heap'], globals=row['globals']), tag
        elif tag == 'refuse_constant_guard':
            # Preserve the historical row name: literal True now uses the same loop cursor.
            assert stock[tag]['error'] is None and reached['completion'].endswith('.normal'), tag
            assert row['seeded'] == 'Except.ok ()' and row['globals'] == reached['globals'], tag
        else:
            assert row['globals'] == reached['globals'], tag
            if tag == 'guard_rechecks_after_body':
                assert stock[tag]['error'][0] == 'ZeroDivisionError', tag
                assert 'zeroDivision' in reached['completion'] and 'zeroDivision' in row['seeded'], tag
                assert row['globals']['x'] == 0 and row['globals']['marker'] is row['globals']['tail'] is None, tag
            else:
                assert stock[tag]['error'][0] == 'TypeError' and row['globals']['z'] == 7, tag
                assert reached['completion'].endswith('.scalarProfile') and '.ModuleFailure.unsupported' in row['seeded'], tag


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--upstream', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    observation = PEER['LEAN'].replace('"ordinary_at_3", runPrefixView 3', '"ordinary_at_4", runPrefixView 4')
    report = PEER['observe'](args.upstream, pins=PINS, controls=CONTROLS, lean_observer=observation)
    args.output.write_text(json.dumps(report, indent=2) + '\n')
    check(report)
    print(f"Passed {len(report['cpython'])} CPython 3.13.5 observations")


if __name__ == '__main__':
    main()
