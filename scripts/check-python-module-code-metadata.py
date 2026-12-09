#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Check module code-name membership on unchanged scope pins and live bindings."""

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
    'testscope2.py': '165059c9f935fcce6098def5700e4b200471cd2d6d1f71d6279b43011f0f924e',
    'testscope4.py': 'a18091584f2b92d8eeb7a5086cefd0f147ac918f89b3ec9c3da71c4bb8e37f8e',
    'testscope6.py': '77d0c72a361dc0a4af94f4936639cbb2f978c82f33ba4657012adbc82706a13c',
}
NAMES = ('x', 'marker', 'tail')
FIELDS = ('co_cellvars', 'co_names')
CONTROLS = {
    'live_alias': '''x = 2
def f():
    global x
    x = 7
alias = f
def f():
    pass
assert "x" in alias.__code__.co_names
marker = 1
assert "x" in f.__code__.co_names
tail = 1
''',
    'live_owned_cells': '''x = 2
def f():
    x = 3
    def g():
        assert x == 3
    g()
assert "x" in f.__code__.co_cellvars
marker = 1
assert "g" in f.__code__.co_cellvars
tail = 1
''',
    'missing_receiver': 'marker = 4\nassert "x" in absent.__code__.co_names\ntail = 1\n',
    'non_function': 'marker = 4\nf = 1\nassert "x" in f.__code__.co_cellvars\ntail = 1\n',
    'unprofiled_emission': 'def f():\n    return 2 + 3\nmarker = 4\nassert "x" in f.__code__.co_names\ntail = 1\n',
    'refuse_negated': 'def f():\n    pass\nassert "x" not in f.__code__.co_names\n',
    'refuse_read_as_value': 'def f():\n    pass\nx = f.__code__.co_cellvars\n',
}
LEAN = PEER['LEAN'].replace(json.dumps(PEER['NAMES']), json.dumps(NAMES))


def stock(tag, tree, code):
    space = {'__builtins__': {}}
    entries, top_entries, reads = [], [], []
    checks = {}
    for node in tree.body:
        if (isinstance(node, ast.Assert) and isinstance(node.test, ast.Compare)
                and len(node.test.comparators) == 1):
            field = node.test.comparators[0]
            if (isinstance(field, ast.Attribute) and field.attr in FIELDS
                    and isinstance(field.value, ast.Attribute) and field.value.attr == '__code__'
                    and isinstance(field.value.value, ast.Name)):
                checks[node.lineno] = (field.value.value.id, field.attr)

    def trace(frame, event, arg):
        if frame.f_code.co_filename == tag:
            if event == 'call' and frame.f_code.co_name != '<module>':
                entries.append(frame.f_code.co_name)
                if frame.f_back.f_code.co_name == '<module>':
                    top_entries.append(frame.f_code.co_name)
            if event == 'line' and frame.f_code.co_name == '<module>' and frame.f_lineno in checks:
                receiver, field = checks[frame.f_lineno]
                function = space.get(receiver)
                names = list(getattr(function.__code__, field)) if hasattr(function, '__code__') else None
                reads.append([receiver, field, names])
        return trace

    error = None
    previous = sys.gettrace()
    try:
        sys.settrace(trace)
        exec(code, space)
    except Exception as exc:
        error = [type(exc).__name__, *exc.args]
    finally:
        sys.settrace(previous)
    return dict(error=error, entries=entries, top_entries=top_entries, reads=reads,
                globals={name: space.get(name) for name in NAMES})


def observe(upstream):
    hashes, cases, reference, lean, snippets = {}, dict(CONTROLS), {}, {}, []
    for name, digest in PINS.items():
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
    for i, (tag, source) in enumerate(cases.items()):
        tree = ast.parse(source)
        reference[tag] = stock(tag, tree, compile(source, tag, 'exec', dont_inherit=True, optimize=0))
        _, marker, module = PEER['PEER']['EMIT'](tree, source).partition('public def pythonSource')
        assert marker, tag
        snippets.append(f'section\nopen Source\nprivate def p{i}' + module.replace(' : Module ', ' : Source.Module ', 1)
                        + f'\n#eval observe "{tag}" "empty" p{i}\nend\n')
    replay = PEER['REPLAY']
    for i in range(0, len(snippets), 16):
        lean.update(replay['run_batch'](ROOT, replay['PREAMBLE'] + LEAN, snippets[i:i+16]))
    return dict(revision=subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip(),
                hashes=hashes, cpython=reference, lean=lean)


def check(report):
    assert set(report['cpython']) == set(report['lean'])
    for tag, row in report['lean'].items():
        if tag.startswith('refuse_'):
            assert 'expressionProfile' in row['compiler'], tag
            continue
        reached, cp = row['ordinary'], report['cpython'][tag]
        assert reached == row['finite'] and row['prefix_parity'], tag
        assert len(reached['enters']) == len(cp['entries']), tag
        assert reached['heap'] == row['heap'] and not row['heap']['writes'], tag
        assert reached['globals'] == row['globals'] == cp['globals'], tag
        assert [receipt[0] for receipt in row['receipts']] == cp['top_entries'], tag
        assert all('Except.ok' in receipt[1] and receipt[2] is None for receipt in row['receipts']), tag
        if tag in ('non_function', 'unprofiled_emission'):
            fault, error = ('nonFunction', 'AttributeError') if tag == 'non_function' else ('unprofiled', 'AssertionError')
            assert cp['error'][0] == error and row['globals']['tail'] is None, tag
            assert all('codeMetadataFault' in outcome and fault in outcome
                       for outcome in (reached['completion'], row['seeded'])), tag
        elif cp['error'] is None:
            assert reached['completion'].endswith('.normal') and row['seeded'] == 'Except.ok ()', tag
        elif cp['error'][0] == 'AssertionError':
            assert reached['completion'].endswith('.assertionError') and '.Raised.assertionError' in row['seeded'], tag
        else:
            assert cp['error'][0] == 'NameError', tag
            assert all('nameError "absent"' in outcome for outcome in (reached['completion'], row['seeded'])), tag
    assert report['cpython']['live_alias']['reads'] == [['alias', 'co_names', ['x']], ['f', 'co_names', []]]
    assert report['cpython']['live_owned_cells']['reads'] == [['f', 'co_cellvars', ['x']]] * 2
    for tag in ('testscope2.py:24', 'testscope4.py:19'):
        assert report['cpython'][tag]['error'] is None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--upstream', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    report = observe(args.upstream)
    args.output.write_text(json.dumps(report, indent=2) + '\n')
    check(report)
    print(f"Passed {len(report['cpython'])} CPython 3.13.5 observations and {len(report['hashes'])} physical pin hashes")


if __name__ == '__main__':
    main()
