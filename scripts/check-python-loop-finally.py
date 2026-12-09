#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Pinned loop/finally completions, cutoff and cleanup-state differential."""

import argparse
import json
from pathlib import Path
import runpy
import sys

ROOT = Path(__file__).resolve().parents[1]
PEER = runpy.run_path(str(ROOT / 'scripts/check-python-bounded-tuple-for.py'))
PINS = {
    'testloopfinally2.py': '16b26684303feef66af36eb1b59c1328af70e13c86ced9afdf287e22a35423ea',
    'testloopfinally3.py': '8e687fbfad872685d91c9d35d43e49d8eb12820d5823c9a53fb5b5ac5568aa57',
    'testloopfinally4.py': '1537af37bb3c4ad559587a8c146d67969b158e31d5f87cfede74449b1abb89ad',
    'testloopfinally6.py': 'fc0bc93c5b4ab934f7802e3b8a7e12c5c24d19ca310b6b9e3ec50605c17ef5c8',
    'testloopfinally7.py': 'b0ad2fb846fd788ddc8e3bd1465a3d998ca32824baf88fb81c7cd166e839f8a6',
    'testloopfinally8.py': 'ca354c426f0e34e5bcf45d73f83193c851a3f3024a6b57dc325a3449200a60b1',
    'testloopfinally9.py': '74dec251f0195bab821ded4def0c56b2905facb359c9a1ca87fd6c3e9f966288',
}
CONTROLS = {
    'normal_cleanup_then_tail': 'for x in (1,2):\n    try:\n        y=x\n    finally:\n        z=y\n    marker=z\nelse:\n    tail=x\n',
    'continue_overrides_break': 'for x in (1,2):\n    try:\n        break\n    finally:\n        z=x\n        continue\nelse:\n    tail=z\n',
    'break_overrides_continue': 'for x in (1,2):\n    try:\n        continue\n    finally:\n        z=x\n        break\nelse:\n    tail=missing\n',
    'normal_cleanup_preserves_raised': 'for x in (1,2):\n    try:\n        z=marker\n    finally:\n        marker=x\nelse:\n    tail=1\n',
    'cleanup_raise_replaces_first': 'for x in (1,2):\n    try:\n        z=missing_first\n    finally:\n        marker=x\n        y=missing_second\n',
    'cleanup_assert_replaces_continue': 'for x in (1,2):\n    try:\n        continue\n    finally:\n        marker=x\n        assert False\nelse:\n    tail=1\n',
    'loop_exit_overrides_assertion': 'for x in (1,2):\n    try:\n        assert False\n    finally:\n        marker=x\n        break\nelse:\n    tail=1\n',
    'cleanup_continue_overrides_raised': 'for x in (1,2):\n    try:\n        y=missing\n    finally:\n        marker=x\n        continue\nelse:\n    tail=x\n',
    'bare_raise_inactive_on_pending_break': 'for x in (1,2):\n    try:\n        break\n    finally:\n        marker=x\n        raise\n',
    'bare_raise_finds_ambient_exception': 'for x in (1,2):\n    try:\n        z=missing_outer\n    finally:\n        try:\n            marker=x\n        finally:\n            raise\n',
    'inner_cleanup_break_targets_inner': 'for x in (1,2):\n    for y in (3,4):\n        try:\n            continue\n        finally:\n            marker=x+y\n            break\n    else:\n        z=missing\nelse:\n    tail=x+y\n',
    'inner_loop_does_not_replace_pending_exit': 'for x in (1,2):\n    try:\n        break\n    finally:\n        for y in (3,4):\n            break\n        else:\n            z=missing\n        marker=x+y\nelse:\n    tail=missing\n',
    'cutoff_break_in_cleanup': 'marker=0\nfor x in (3,4):\n    try:\n        z=x\n        break\n    finally:\n        marker=8\n        y=9\nelse:\n    tail=10\ntail=1\n',
    'cutoff_raise_in_cleanup': 'marker=0\nfor x in (3,4):\n    try:\n        z=x\n        y=missing_body\n    finally:\n        marker=8\n        y=9\nelse:\n    tail=10\ntail=1\n',
    'refuse_runtime_tag': 'marker=0\nfor x in (1,2):\n    try:\n        assert None <= x\n    finally:\n        marker=x\n',
    'refuse_protected_handlers': 'for x in (1,2):\n    try:\n        y=x\n    except NameError:\n        pass\n    finally:\n        z=x\n',
    'refuse_unchecked_dead_tail': 'for x in (1,2):\n    try:\n        break\n        hidden_call()\n    finally:\n        y=x\n',
}


def captured_stock_prefix(tag):
    """Observe, without modifying stock execution, just before the second cleanup write."""
    source = CONTROLS[tag]
    line = source.splitlines().index('        y=9') + 1
    checkpoint = []

    def trace(frame, event, arg):
        if frame.f_code.co_filename == tag and event == 'line' and frame.f_lineno == line:
            checkpoint.append({n: frame.f_globals.get(n) for n in PEER['NAMES']})
        return trace

    previous = sys.gettrace()
    try:
        sys.settrace(trace)
        PEER['cpython'](tag, compile(source, tag, 'exec', dont_inherit=True, optimize=0))
    finally:
        sys.settrace(previous)
    assert len(checkpoint) == 1, tag
    return checkpoint[0]


def check(report):
    lean, stock = report['lean'], report['cpython']
    runtime = {k for k, v in stock.items() if v['error'] and v['error'][0] == 'RuntimeError'}
    special = runtime | {'refuse_runtime_tag'} | {k for k in lean if k.startswith('cutoff')}
    PEER['check']({**report, 'lean': {k: v for k, v in lean.items() if k not in special}})
    for tag in special:
        row = lean[tag]
        reached = row['ordinary']
        assert reached == row['finite'] and row['prefix_parity'], tag
        assert not reached['enters'] and not row['receipts'], tag
        assert reached['heap'] == row['heap'] == {'cells': [37], 'writes': []}, tag
        if tag.startswith('cutoff'):
            assert reached['globals'] == stock[tag]['globals'], tag
            assert 'tupleForFuelExhausted' in row['seeded'], tag
            assert row['globals'] == report['stock_prefixes'][tag] == dict(x=3, y=None, z=3, marker=8, tail=None), tag
            assert row['ordinary_at_6'] == dict(live=True, heap=row['heap'], globals=row['globals']), tag
            if tag == 'cutoff_break_in_cleanup':
                assert stock[tag]['error'] is None and reached['completion'].endswith('.normal'), tag
            else:
                assert stock[tag]['error'][0] == 'NameError' and 'nameError "missing_body"' in reached['completion'], tag
        elif tag in runtime:
            assert stock[tag]['error'] == ['RuntimeError', 'No active exception to reraise'], tag
            assert 'noActiveException' in reached['completion'] and 'noActiveException' in row['seeded'], tag
            assert row['globals'] == reached['globals'] == stock[tag]['globals'], tag
        else:
            # This is a model refusal, not Python TypeError; it must not be caught or run cleanup.
            assert stock[tag]['error'][0] == 'TypeError' and stock[tag]['globals']['marker'] == 1, tag
            assert reached['completion'].endswith('.scalarProfile') and '.ModuleFailure.unsupported' in row['seeded'], tag
            assert row['globals'] == reached['globals'] and row['globals']['marker'] == 0, tag


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--upstream', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    observer = PEER['LEAN'].replace('"ordinary_at_3", runPrefixView 3', '"ordinary_at_6", runPrefixView 6')
    observer = observer.replace('profile == "cutoff" then 2 else 512', 'profile == "cutoff" then 5 else 512')
    report = PEER['observe'](args.upstream, pins=PINS, controls=CONTROLS, lean_observer=observer)
    report['stock_prefixes'] = {tag: captured_stock_prefix(tag) for tag in CONTROLS if tag.startswith('cutoff')}
    args.output.write_text(json.dumps(report, indent=2) + '\n')
    check(report)
    print(f"Passed {len(report['cpython'])} CPython 3.13.5 observations plus two cleanup checkpoints")


if __name__ == '__main__':
    main()
