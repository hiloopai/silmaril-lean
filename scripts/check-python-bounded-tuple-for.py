#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Pinned module-level integer tuple loops and reached-state controls."""

import argparse
import ast
import hashlib
import json
from pathlib import Path
import runpy
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
PEER = runpy.run_path(str(ROOT / 'scripts/check-python-linked-name-augment.py'))
PREFIX = 'tests/python/programs/original/k-python/programs/'
PINS = {
    'testfor1.py': 'bab734319b53f9731c103cf5475201aa60be9dafc8f45e9ce67520458390c1c6',
    'testfor2.py': 'b5ada561a008c95464ef075927c3b97b589190943c5bf76b99edd2affcd3a11c',
    'testfor3.py': '8d9c7234547cb01e8c3182b164319e860ba397768b612d083c0d6b4747298ccb',
    'testfor4.py': '8c22d617bc7ac854d5e9341e5f103aad6e581475ec04521f3ec285072cd8724b',
}
NAMES = ('x', 'y', 'z', 'marker', 'tail')
LEAN = PEER['LEAN'].replace(
    '["global_x", "marker", "x", "tail", "f", "inc", "dec", "g", "h"]',
    json.dumps(NAMES),
).replace(
    '  | _ => Json.null\n\nprivate def observe',
    '  | .ready reached _ => Json.mkObj [("live", toJson true), ("heap", viewHeap reached.heap),\n'
    '      ("globals", Json.mkObj (names.map fun n => (n, bindingView (reached.globals n))))]\n'
    '  | _ => Json.null\n\nprivate def observe',
).replace(
    '("prefix_parity", toJson ((List.range 64)',
    '("ordinary_at_3", runPrefixView 3), ("prefix_parity", toJson ((List.range 192)',
)

CONTROLS = {
    'empty_preserves_target': 'x=91\nfor x in ():\n    x=missing\nelse:\n    y=x\n',
    'empty_does_not_create_target': 'for x in ():\n    pass\nelse:\n    y=x\n',
    'negative_duplicate_order': 'z=0\nfor x in (-3,2,-3):\n    z=z+x\nelse:\n    assert z == -4 and x == -3\n',
    'continue_can_exhaust': 'z=1\nfor x in (0,1):\n    if x == 1:\n        continue\n    z=z+1\nelse:\n    y=z\n',
    'nested_break_owns_else': 'for x in (1,2):\n    for y in (5,6):\n        break\n    else:\n        assert False\nelse:\n    z=x+y\n',
    'inner_else_continues_outer': 'z=0\nfor x in (1,2):\n    for y in ():\n        pass\n    else:\n        continue\n    z=100\nelse:\n    z=z+x\n',
    'inner_else_breaks_outer': 'for x in (1,2):\n    for y in ():\n        pass\n    else:\n        break\nelse:\n    assert False\n',
    'break_skips_else': 'for x in (2,3):\n    break\nelse:\n    y=missing\nz=x\n',
    'body_writes_are_live': 'for x in (1,2):\n    y=x\n    x=17\nelse:\n    assert x == 17\n',
    'body_lookup_keeps_reached': 'z=0\nfor x in (1,2,3):\n    z=z+x\n    if x == 2:\n        y=missing\nelse:\n    z=10\ntail=17\n',
    'guard_right_error_before_tag_check': 'z=None\nfor x in (1,):\n    if z <= missing:\n        z=0\n',
    'assert_short_circuit': 'for x in (0,):\n    assert x and missing\nelse:\n    z=1\n',
    'else_raises_after_items': 'for x in (1,2):\n    y=x\nelse:\n    y=missing\nz=0\n',
    'cutoff_after_store': 'z=0\nfor x in (1,2):\n    z=x\nelse:\n    marker=7\ntail=9\n',
    'refuse_iterator_name': 'y=(1,2)\nfor x in y:\n    pass\n',
    'refuse_dynamic_member': 'y=1\nfor x in (y,):\n    pass\n',
    'refuse_list': 'for x in [1,2]:\n    pass\n',
    'refuse_unpack_target': 'for x,y in ((1,2),):\n    pass\n',
    'refuse_protected': 'for x in (1,2):\n    try:\n        y=x\n    finally:\n        pass\n',
    'refuse_resource_depth': 'for x in (1,):\n    for y in (1,):\n        for z in (1,):\n            pass\n',
    'refuse_resource_count': 'for x in (1,2,3,4,5,6,7,8,9):\n    pass\n',
    'refuse_runtime_tag': 'z=None\nfor x in (1,2):\n    assert z <= x\n',
}


def cpython(tag, code):
    globals_ = {'__builtins__': {}}
    error = None
    try:
        exec(code, globals_)
    except Exception as exc:
        error = [type(exc).__name__, *exc.args]
    bound_none = 'Silmaril.Languages.Python.Core.Closure.Value.none'
    return {'error': error, 'globals': {n: bound_none if n in globals_ and globals_[n] is None else globals_.get(n)
                                        for n in NAMES}}


def observe(upstream, pins=PINS, controls=CONTROLS, lean_observer=LEAN):
    hashes, cases, stock, lean = {}, dict(controls), {}, {}
    for name, digest in pins.items():
        raw = (upstream / PREFIX / name).read_bytes()
        assert hashlib.sha256(raw).hexdigest() == digest, name
        lines = raw.splitlines(keepends=True)
        for n in range(1, len(lines) + 1):
            prefix = b''.join(lines[:n])
            tag = f'{name}:{n}'
            hashes[tag] = hashlib.sha256(prefix).hexdigest()
            try:
                compile(prefix, tag, 'exec', dont_inherit=True, optimize=0)
            except SyntaxError:
                continue
            cases[tag] = prefix.decode()
    snippets = []
    for index, (tag, source) in enumerate(cases.items()):
        stock[tag] = cpython(tag, compile(source, tag, 'exec', dont_inherit=True, optimize=0))
        _, marker, code = PEER['PEER']['EMIT'](ast.parse(source), source).partition('public def pythonSource')
        assert marker, tag
        profile = 'cutoff' if tag.startswith('cutoff') else 'empty'
        snippets.append(f'section\nopen Source\nprivate def p{index}' + code.replace(' : Module ', ' : Source.Module ', 1)
                        + f'\n#eval observe "{tag}" "{profile}" p{index}\nend\n')
    replay = PEER['REPLAY']
    for i in range(0, len(snippets), 16):
        lean.update(replay['run_batch'](ROOT, replay['PREAMBLE'] + lean_observer, snippets[i:i+16]))
    return dict(revision=subprocess.check_output(['git','rev-parse','HEAD'], cwd=ROOT, text=True).strip(),
                hashes=hashes, cpython=stock, lean=lean)


def check(report):
    # Keep these historical row names for comparisons with the prior pin:
    # These protected bodies now run, but their sources and stock results are unchanged.
    now_admitted = {'refuse_protected', 'refuse_protected_exit', 'refuse_protected_handlers'}
    for tag, row in report['lean'].items():
        stock = report['cpython'][tag]
        if tag.startswith('refuse_') and tag != 'refuse_runtime_tag' and tag not in now_admitted:
            assert 'statementProfile' in row.get('compiler', ''), tag
            continue
        reached = row['ordinary']
        assert reached == row['finite'] and row['prefix_parity'], tag
        assert not reached['enters'] and not row['receipts'], tag
        assert reached['heap'] == row['heap'] == {'cells': [37], 'writes': []}, tag
        error = stock['error']
        if tag.startswith('cutoff'):
            assert reached['globals'] == stock['globals'] and reached['completion'].endswith('.normal'), tag
            assert 'tupleForFuelExhausted' in row['seeded'], tag
            assert row['globals'] == dict(x=1, y=None, z=1, marker=None, tail=None), tag
            assert row['ordinary_at_3'] == dict(live=True, heap=row['heap'], globals=row['globals']), tag
            continue
        assert reached['globals'] == row['globals'] == stock['globals'], tag
        if error is None:
            assert reached['completion'].endswith('.normal') and row['seeded'] == 'Except.ok ()', tag
        elif error[0] == 'NameError':
            name = error[1].split("'")[1]
            assert f'nameError "{name}"' in reached['completion'] and f'nameError "{name}"' in row['seeded'], tag
        elif error[0] == 'AssertionError':
            assert reached['completion'].endswith('.assertionError') and '.Raised.assertionError' in row['seeded'], tag
        else:
            assert tag == 'refuse_runtime_tag' and error[0] == 'TypeError', tag
            assert reached['completion'].endswith('.scalarProfile') and '.ModuleFailure.unsupported' in row['seeded'], tag


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--upstream', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    report = observe(args.upstream)
    args.output.write_text(json.dumps(report, indent=2) + '\n')
    check(report)
    print(f"Passed {len(report['cpython'])} CPython 3.13.5 observations")


if __name__ == '__main__':
    main()
