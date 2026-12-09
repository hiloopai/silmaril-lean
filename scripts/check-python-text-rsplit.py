#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Check pinned literal rsplit assertions and reached lists against CPython 3.13.5."""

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
PIN = 'k-python/programs/teststrings5.py'
DIGEST = '863d7f11bbe4cbdd958dee37be26fa520979fb351bb17a7a32676179c4ed3bf9'


def expr(receiver, *args):
    return f'{receiver!r}.rsplit({", ".join(map(repr, args))})'


def assertion(call, wanted, message=None):
    return f'assert {call} == {wanted!r}' + ('' if message is None else f', {message}') + '\ntail = 1\n'


# The expected readback is independent of the model. Each successful assertion
# allocates the returned list, then the literal expectation; the message does not run.
PASSED = {
    'zero': (expr(',a,,', ',', 0), [',a,,']),
    'right_one': (expr('a,b,c,d', ',', 1), ['a,b,c', 'd']),
    'right_two': (expr('a,b,c,d', ',', 2), ['a,b', 'c', 'd']),
    'overlap': (expr('aaa', 'aa', 1), ['a', '']),
    'multichar': (expr('a::::b::', '::', -1), ['a', '', 'b', '']),
    'negative': (expr(',a,,b,', ',', -5), ['', 'a', '', 'b', '']),
    'empty_source': (expr('', ',', -1), ['']),
    'no_match': (expr('abcdef', 'ghijk', -1), ['abcdef']),
    'longer_sep': (expr('a', 'abcd', 8), ['a']),
    'max_limit': (expr(',' * 128, ',', 128), [''] * 129),
    'all_separators': (expr(',' * 128, ',', -128), [''] * 129),
    'explicit_ws': (expr('a\u00a0b\u2003c\u00a0', '\u00a0', 1), ['a\u00a0b\u2003c', '']),
    'surrogate_points': (expr('\ud800\U0001f4a9\ud800', '\ud800', 1), ['\ud800\U0001f4a9', '']),
    'default_limit': (expr('a,b,', ','), ['a', 'b', '']),
}
# CPython whitespace includes the four C0 information separators; U+200B,
# U+FEFF and U+180E are not delimiters. These are refusals, not a modeled table.
WHITESPACE = ''.join(map(chr, [*range(9, 14), *range(28, 33), 0x85, 0xA0, 0x1680,
                               *range(0x2000, 0x200B), 0x2028, 0x2029, 0x202F, 0x205F, 0x3000]))
REFUSALS = {
    'whitespace_class': (expr(''.join(f'{point}x' for point in WHITESPACE)), ['x'] * len(WHITESPACE)),
    'not_whitespace': (expr('\u180e\u200b\ufeff'), ['\u180e\u200b\ufeff']),
    'default_sep': (expr('\t\u00a0alpha\u2003beta\u0085'), ['alpha', 'beta']),
    'none_sep': (expr('\u202falpha\u3000beta\u2003', None, 1), ['\u202falpha', 'beta']),
    'none_zero': (expr(' \ta  b \u00a0', None, 0), [' \ta  b']),
    'whitespace_only': (expr('\t\u2028\u3000'), []),
    'limit_refusal': (expr('1,2', ',', 129), ['1', '2']),
    'negative_limit_refusal': (expr('1,2', ',', -129), ['1', '2']),
    'receiver_refusal': (expr('a' * 129, ',', 1), ['a' * 129]),
    'separator_refusal': (expr('a', 'x' * 33, 1), ['a']),
    'direction_refusal': ("'a,b,c'.split(',', 1)", ['a', 'b,c']),
    'keyword_refusal': ("'a,b,c'.rsplit(',', maxsplit=1)", ['a,b', 'c']),
    'dynamic_separator': ("'a,b,c'.rsplit(sep, 1)", ['a,b', 'c']),
    'dynamic_count': ("'a,b,c'.rsplit(',', count)", ['a,b', 'c']),
    'dynamic_receiver': ("subject.rsplit(',', 1)", ['a,b', 'c']),
    'bool_count': (expr('a,b,c', ',', True), ['a,b', 'c']),
}
TEST = expr('ab,cd,ef', ',', 1)
PAYLOAD = expr('payload::is::separate', '::', 1)
EMPTY = expr('', '', 0)

LEAN = r'''
open Core.Closure (Heap Value)
open Core.Closure.Finite.Executor (CodeRows)

private def points : Core.Module.TupleDispatch.Element → List Nat
  | .text text => text.points.map UInt32.toNat
  | _ => []

private def cell (heap : Heap) (i : Nat) : Json :=
  match heap.contents i with
  | some (.flatList list) => toJson ((heap.flatListContents? list).map (List.map points))
  | _ => Json.null

private def snapshot (heap : Heap) (globals : String → Option Value) : Json := Json.mkObj [
  ("cells", toJson ((List.range heap.next).map (cell heap))), ("writes", toJson heap.globalWrites.length),
  ("tail", match globals "tail" with | some (.int n) => toJson n | _ => Json.null)]

private def observation {scope : Source.Scope} : State scope → Json
  | .finished s (.raised (.raisedInstance (.assertionList payload))) =>
    Json.mkObj [("tag", toJson ("AssertionError" : String)), ("payload", toJson payload.address),
      ("state", snapshot s.heap s.globals)]
  | .finished s result => Json.mkObj [("tag", toJson (reprStr result)), ("state", snapshot s.heap s.globals)]
  | .ready s _ => Json.mkObj [("tag", toJson ("ready" : String)), ("state", snapshot s.heap s.globals)]
  | .calling inv _ => match inv.state with
    | .running heap _ _ _ => Json.mkObj [("tag", toJson ("calling" : String)),
        ("state", snapshot heap (heap.lookupGlobal inv.globals))]
    | _ => Json.mkObj [("tag", toJson ("calling-advanced" : String))]
  | _ => Json.null

private def seededTag : Except Seeded.ModuleFailure Unit → Json
  | .error (.raised (.runtime (.raisedInstance (.assertionList payload)))) => toJson payload.address
  | other => toJson (reprStr other)

private def observe (tag : String) (source : Source.Module) : IO Unit := do
  let row := match compile source with
    | .error error => Json.mkObj [("compiler", toJson (reprStr error))]
    | .ok compiled =>
      let initial : State compiled.checked.tree.scope := .ready
        (Seeded.callbackSession .empty .empty) compiled.instructions
      let rows := compiled.entries.zipIdx.foldl (fun (rows : CodeRows) (entry, key) => rows.insert key entry) ∅
      let byOrdinary := fun n => observation (runPrefix compiled.table n initial).2
      let byFinite := fun n => observation (runPrefixFinite rows n initial).2
      let seed := Seeded.run .empty compiled .empty
      let globals name := (seed.residual.lookupGlobal name).bind Seeded.ordinaryValue?
      let (capture, heap) := Heap.empty.allocate (.namespaceDictionaryData [])
      let captured := Seeded.runWithFrameBuiltins .empty compiled heap ⟨capture.address⟩
      let capturedGlobals name := (captured.residual.lookupGlobal name).bind Seeded.ordinaryValue?
      Json.mkObj [("ordinary", byOrdinary 256), ("finite", byFinite 256),
        ("prefixes", toJson ((List.range 16).map byOrdinary)),
        ("prefix_parity", toJson ((List.range 16).all fun n => byOrdinary n == byFinite n)),
        ("seeded", seededTag seed.completion), ("seeded_state", snapshot seed.heap globals),
        ("receipts", toJson seed.calls.length), ("captured", seededTag captured.completion),
        ("captured_state", snapshot captured.heap capturedGlobals), ("captured_receipts", toJson captured.calls.length)]
  IO.println ("PY_REPLAY " ++ (Json.mkObj [("path", toJson tag), ("data", row)]).compress)
'''


def code_points(texts):
    return [list(map(ord, text)) for text in texts]


def observe(upstream):
    raw = (upstream / 'tests/python/programs/original' / PIN).read_bytes()
    assert hashlib.sha256(raw).hexdigest() == DIGEST
    sources, hashes = {}, {}
    lines = raw.splitlines(keepends=True)
    for n in range(1, len(lines) + 1):
        prefix = b''.join(lines[:n]); tag = f'{PIN}:{n}'
        hashes[tag], sources[tag] = hashlib.sha256(prefix).hexdigest(), prefix.decode()
    sources.update({tag: assertion(*case) for tag, case in (PASSED | REFUSALS).items()})
    for tag, prelude in {'dynamic_separator': "sep=','\n", 'dynamic_count': 'count=1\n',
                         'dynamic_receiver': "subject='a,b,c'\n"}.items():
        sources[tag] = prelude + sources[tag]
    sources.update({
        'discard': TEST + '\ntail = 1\n',
        'failure_no_message': assertion(TEST, ['wrong']),
        'failure_payload': assertion(TEST, ['wrong'], PAYLOAD),
        'failure_empty_payload': assertion(TEST, ['wrong'], EMPTY),
        'skip_empty_payload': assertion(TEST, ['ab,cd', 'ef'], EMPTY),
        'early_empty_separator': assertion(EMPTY, [''], PAYLOAD),
        'omitted_limit_empty_separator': assertion(expr('a', ''), ['a']),
        'overflow_refusal': assertion(expr('a', ',', 1 << 65), ['a']),
        'type_refusal': assertion(expr('a', 1, 1), ['a']),
    })
    stock, model, snippets = {}, {}, []
    emitter = PEER['PEER']['EMIT']; replay = PEER['REPLAY']
    for i, (tag, source) in enumerate(sources.items()):
        scope, status = {'__builtins__': {}}, {'tag': 'normal'}
        try:
            exec(compile(source, tag, 'exec', dont_inherit=True, optimize=0), scope)
        except AssertionError as error:
            status = dict(tag='AssertionError', args=[code_points(arg) for arg in error.args])
        except (ValueError, TypeError, OverflowError) as error:
            status = dict(tag=type(error).__name__, message=str(error))
        stock[tag] = dict(status, tail=scope.get('tail'))
        _, marker, body = emitter(ast.parse(source), source).partition('public def pythonSource')
        assert marker, tag
        snippets.append(f'section\nopen Source\nprivate def p{i}' + body.replace(' : Module ', ' : Source.Module ', 1)
                        + f'\n#eval observe "{tag}" p{i}\nend')
    for i in range(0, len(snippets), 16):
        model.update(replay['run_batch'](ROOT, replay['PREAMBLE'] + LEAN, snippets[i:i + 16]))
    return dict(revision=subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip(),
                hashes=hashes, cpython=stock, lean=model)


def check(report):
    pinned_pairs = [['5,6,7'], ['5,6', '7'], ['5', '6', '7', '8', '9', '0']]
    model = report['lean']
    for tag, row in model.items():
        cp = report['cpython'][tag]
        if tag in REFUSALS or tag in ('overflow_refusal', 'type_refusal'):
            assert 'expressionProfile' in row['compiler'], (tag, row)
            continue
        assert row['ordinary'] == row['finite'] and row['prefix_parity'], tag
        assert row['receipts'] == row['captured_receipts'] == 0, tag
        ordinary = row['ordinary']; state = ordinary['state']; cells = state['cells']
        assert state == row['seeded_state'] and state['writes'] == 0 and cp['tail'] == state['tail'], tag
        assert row['captured_state'] == dict(state, cells=[None, *cells]), tag
        if cp['tag'] == 'normal':
            assert ordinary['tag'].endswith('.normal') and row['seeded'] == row['captured'] == 'Except.ok ()', tag
        elif tag == 'failure_payload':
            assert cp['tag'] == ordinary['tag'] == 'AssertionError', tag
            payload = ordinary['payload']; assert payload == row['seeded'] == 2 and row['captured'] == 3
            assert [cells[payload]] == cp['args'] == [code_points(['payload::is', 'separate'])]
        elif cp['tag'] == 'AssertionError':
            assert cp['args'] == [] and all('assertionError' in stop for stop in (ordinary['tag'], row['seeded'], row['captured'])), tag
        else:
            assert cp['tag'] == 'ValueError' and cp['message'] == 'empty separator', tag
            assert all('valueError' in stop for stop in (ordinary['tag'], row['seeded'], row['captured'])), tag
        if tag in PASSED:
            assert cells == [code_points(PASSED[tag][1])] * 2, tag
        if tag.startswith(PIN + ':'):
            assert cells == [code_points(items) for items in pinned_pairs[:int(tag.rsplit(':', 1)[1])] for _ in (0, 1)], tag
    expected = {'discard': [['ab,cd', 'ef']], 'failure_no_message': [['ab,cd', 'ef'], ['wrong']],
                'failure_payload': [['ab,cd', 'ef'], ['wrong'], ['payload::is', 'separate']],
                'failure_empty_payload': [['ab,cd', 'ef'], ['wrong']],
                'skip_empty_payload': [['ab,cd', 'ef'], ['ab,cd', 'ef']],
                'early_empty_separator': [], 'omitted_limit_empty_separator': []}
    for tag, contents in expected.items():
        assert model[tag]['ordinary']['state']['cells'] == list(map(code_points, contents)), tag
    paused = next(row for row in model['failure_payload']['prefixes'] if row['tag'] == 'calling')
    assert paused['state'] == {'cells': [], 'writes': 0, 'tail': None}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--upstream', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--baseline', action='store_true')
    args = parser.parse_args()
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    report = observe(args.upstream)
    args.output.write_text(json.dumps(report, indent=2) + '\n')
    if not args.baseline:
        check(report)
    print(f'{len(report["cpython"])} observations; {len(report["hashes"])} physical-prefix hashes')


if __name__ == '__main__':
    main()
