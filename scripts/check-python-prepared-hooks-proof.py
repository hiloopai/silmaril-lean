#!/usr/bin/env python3
"""Hash-checked, proof-carrying prefix probe; not a CPython/parity oracle.

Consumes an explicitly supplied corpus file. Does not download or redistribute
source. The generated source AST remains in a temporary directory, not the repo.
"""
import argparse
import ast
from hashlib import sha256
import json
from pathlib import Path
import runpy
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
DIGEST = 'ad6cf9a0bbd4ac7a071acfc93435a72932bcde28a33bbc0ed4f5aca0920fb04b'
PIN = 'b7ff99372dd24845cf84e58c96b877f15764b276'
MODULE = 'Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.PreparedHooks.SourcePrefix.Thms'


def generated(raw):
    checker = runpy.run_path(str(ROOT / 'scripts/check-python-captured-class-hooks.py'))
    text = raw.decode('utf-8')
    source = checker['EMIT'](ast.parse(text), text).split('public def pythonSource : Module :=', 1)[1]
    lean = checker['LEAN'].replace('module\n', f'module\nimport {MODULE}\nmeta import {MODULE}\n', 1)
    prefix_anchor = 'let prior := Seeded.runInstructionsIn space ctx before'
    if lean.count(prefix_anchor) != 1:
        raise RuntimeError('predecessor prefix observer changed')
    lean = lean.replace(prefix_anchor, prefix_anchor + '\n      let sourcePrefix := Seeded.PreparedHooks.SourcePrefix.check? space ctx before')
    old = 'let (events, result) := Seeded.runPreparedClass prior.residual step plan'
    new = '''let certificate : Option ((reached : Seeded.PreparedHooks.SourcePrefix.Reached space ctx before) ×
            Seeded.PreparedHooks.CheckedPrefix reached.space reached.context plan) :=
          sourcePrefix.bind fun reached => (Seeded.PreparedHooks.checkedPrefix? reached.space reached.context plan).map fun checked => ⟨reached, checked⟩
        let rejection := certificate.bind fun checked => (Seeded.PreparedHooks.allocationRejection? checked.2).map fun rejected =>
          Json.mkObj [("phase", toJson "allocate"), ("error", toJson (reprStr rejected.error)), ("events", toJson rejected.events.length)]
        let (events, result) := Seeded.runPreparedClass prior.residual step plan'''
    if lean.count(old) != 1:
        raise RuntimeError('predecessor observer hook changed')
    lean = lean.replace(old, new)
    old = 'Json.mkObj [("entries", toJson entries)'
    if lean.count(old) != 1:
        raise RuntimeError('predecessor observer detail changed')
    lean = lean.replace(old, 'Json.mkObj [("sourcePrefix", toJson sourcePrefix.isSome), ("prefixLength", toJson before.length), ("checkedPrefix", toJson certificate.isSome), ("independentRejection", rejection.getD Json.null), ("entries", toJson entries)')
    lean += '\n#eval probe "exact" (' + source + ') ""\n'
    lean += '\n#eval match compile (' + source + ''') with
  | .error _ => IO.println "PRIOR_C compiler refused"
  | .ok compiled => IO.println ("PRIOR_C " ++ (observation compiled ((stock .builtin).bindGlobal "C" (.int 73)) true).compress)
'''
    return lean


def checked_row(row, prior):
    detail = row['detail']
    assert detail['sourcePrefix'] is True and detail['prefixLength'] == 1, row
    assert detail['checkedPrefix'] is True, row
    assert detail['entries'] == ['__prepare__', '__new__'], row
    assert detail['namespace'] == [['a', 1], ['b', 2]], row
    rejection = detail['independentRejection']
    assert rejection['phase'] == 'allocate' and rejection['events'] == 6, row
    assert 'nameError "type"' in rejection['error'], row
    assert 'nameError "type"' in row['completion'], row
    assert row['C'] == prior, row


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--source', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--lake', default='lake')
    args = parser.parse_args()
    raw = args.source.read_bytes()
    if sha256(raw).hexdigest() != DIGEST:
        parser.error('source SHA-256 does not match the exact pinned witness')
    with tempfile.TemporaryDirectory(prefix='python-prepared-proof-') as tmp:
        path = Path(tmp) / 'Probe.lean'
        path.write_text(generated(raw))
        proc = subprocess.run([args.lake, 'env', 'lean', '-DwarningAsError=true', str(path)],
                              cwd=ROOT, capture_output=True, text=True, check=True)
    records = [json.loads(line.removeprefix('PY_REPLAY ')) for line in proc.stdout.splitlines()
               if line.startswith('PY_REPLAY ')]
    priors = [json.loads(line.removeprefix('PRIOR_C ')) for line in proc.stdout.splitlines()
              if line.startswith('PRIOR_C ')]
    assert len(records) == len(priors) == 1
    rows = records[0]['data']
    assert set(rows) == {'stock_builtin', 'stock_preamble', 'stock_helpers_builtin', 'stock_helpers_preamble'}
    for row in rows.values():
        checked_row(row['captured'], None)
        projected = row['projected']
        assert projected['completion'] == 'Except.ok ()', projected
        assert projected['detail']['entries'] == ['__prepare__', '__new__', '__init__'], projected
        # The checked-prefix interface deliberately requires a captured frame.
        assert projected['detail']['checkedPrefix'] is False, projected
    checked_row(priors[0], 73)
    result = dict(corpus_pin=PIN, source_sha256=DIGEST,
                  observation_kind='compiled evaluation of proof-carrying prefix checks; not a whole-source kernel theorem',
                  rows=rows, prior_C=priors[0])
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(result, indent=2) + '\n')
    print('4 exact captured + 4 projected profiles and prior C: passed')


if __name__ == '__main__':
    main()
