#!/usr/bin/env python3
"""Generate a bounded source-derived actual lowerPlan dispatch equation.

The recursive suffix is an explicit premise, not an external proof input.
All generated data stays in fresh external scratch roots.
"""
import argparse
import ast
import hashlib
from pathlib import Path
import re
import subprocess
import sys

TEMPLATE = r"""
open ModuleClass
set_option maxRecDepth 100000
set_option maxHeartbeats 0
public def replayDispatchStatement : Source.Stmt := Source.replayInputSource.body[STATEMENT_INDEX]?.getD .pass
public def replayDispatchRest : List Source.Stmt := Source.replayInputSource.body.drop NEXT_STATEMENT_INDEX
public def replayDispatchLine : Nat := match replayDispatchStatement with
  | .classDef _ _ _ _ _ line => line | _ => 0
public def replayDispatchAfter (receivers : ModuleReceivers) : ModuleReceivers :=
  { receivers with
    classes := replayClassName :: receivers.classes
    classSuiteConstructs := receivers.classSuiteConstructs.filter (fun (owner, _) => owner != replayClassName) }
public def replayDispatchResult
    (tail : {actions // Translation Source.replayTree NEXT_SCOPE_INDEX replayDispatchRest actions}) :
    {actions // Translation Source.replayTree SCOPE_INDEX (replayDispatchStatement :: replayDispatchRest) actions} :=
  ⟨.methodClassBody (.hooks replayHookClass) :: tail.val,
    .classDefMethod replayChildFound replayChildLocated replayMethodsEq tail.property⟩
public theorem replayDispatch (receivers : ModuleReceivers)
    (tail : {actions // Translation Source.replayTree NEXT_SCOPE_INDEX replayDispatchRest actions})
    (suffix : lowerPlan Source.replayTree NEXT_SCOPE_INDEX replayDispatchRest (replayDispatchAfter receivers) = .ok tail) :
    lowerPlan Source.replayTree SCOPE_INDEX (replayDispatchStatement :: replayDispatchRest) receivers =
      .ok (replayDispatchResult tail) := by
  change (lowerPlan Source.replayTree SCOPE_INDEX (.classDef replayClassName replayClassBases replayClassBody [] [] replayDispatchLine :: replayDispatchRest) receivers) = _
  unfold lowerPlan
  split
  · rename_i missing
    rw [replayChildFound] at missing
    contradiction
  · rename_i child found
    have identity : child = replayClassTree := Option.some.inj (found.symm.trans replayChildFound)
    subst child
    simp only [replayChildLocated, ↓reduceDIte]
    split
    · rename_i code ordinary
      rw [replayMethodFreeRejected] at ordinary
      contradiction
    · rename_i rejected
      split
      · rename_i absent
        rw [replayMethodsEq] at absent
        contradiction
      · rename_i code recognized
        have identity : code = .hooks replayHookClass := Option.some.inj (recognized.symm.trans replayMethodsEq)
        subst code
        change (Except.bind (lowerPlan Source.replayTree NEXT_SCOPE_INDEX replayDispatchRest (replayDispatchAfter receivers)) _) = _
        rw [suffix]
        rfl
#print axioms replayDispatch
"""

p = argparse.ArgumentParser(description=__doc__)
p.add_argument('--repo', type=Path, default=Path(__file__).resolve().parents[1])
p.add_argument('--source', type=Path, required=True)
p.add_argument('--sha256', required=True)
p.add_argument('--out', type=Path, required=True)
p.add_argument('--overlay', type=Path, required=True)
p.add_argument('--logs', type=Path, required=True)
p.add_argument('--lake', default='lake')
a = p.parse_args()
raw = a.source.read_bytes()
if hashlib.sha256(raw).hexdigest() != a.sha256.lower():
    p.error('source SHA-256 mismatch; refusing before scratch creation')
    # Parse only after the hash check. The existing lowering tool validates fresh
    # external roots before any staging; do not write anything before it succeeds.
module = ast.parse(raw, filename=str(a.source))
selected = []
scope_index = 0
for statement_index, statement in enumerate(module.body):
    if isinstance(statement, ast.ClassDef):
        methods = [x for x in statement.body if isinstance(x, ast.FunctionDef)]
        if 2 <= len(methods) <= 3 and all(x.name in {'__prepare__','__new__','__init__'} for x in methods):
            selected.append((statement_index, scope_index))
    if isinstance(statement, (ast.FunctionDef, ast.ClassDef)):
        scope_index += 1
if len(selected) != 1:
    p.error('require exactly one hook candidate; method generator checks supported shape')
subprocess.run([sys.executable, '-IB', str(a.repo / 'scripts/check-python-hook-methods.py'),
                '--repo', str(a.repo), '--source', str(a.source), '--sha256', a.sha256,
                '--out', str(a.out), '--overlay', str(a.overlay), '--logs', str(a.logs),
                '--lake', a.lake], check=True)
relative = Path('Silmaril/Languages/Python/Compile/ModuleEntry/Functions/Defs.lean')
original = (a.repo / relative).read_text()
footer = 'end Silmaril.Languages.Python.Compile.ModuleEntry.Functions\n'
assert original.endswith(footer)
statement_index, scope_index = selected[0]
scaffolding = (TEMPLATE
    .replace('NEXT_STATEMENT_INDEX', str(statement_index + 1))
    .replace('STATEMENT_INDEX', str(statement_index))
    .replace('NEXT_SCOPE_INDEX', str(scope_index + 1))
    .replace('SCOPE_INDEX', str(scope_index)))
# No executable definitions or original attributes are changed; only new
# scratch proof declarations are appended to the original owner prefix.
staged = original[:-len(footer)] + scaffolding + footer
path = a.out / relative
path.parent.mkdir(parents=True, exist_ok=True)
path.write_text(staged)
consumer = a.out / 'DispatchConsumer.lean'
consumer.write_text('''module
public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Defs
open Silmaril.Languages.Python.Compile.ModuleEntry.Functions
#check replayDispatch
#print axioms replayDispatch
''')
olean = a.overlay / relative.with_suffix('.olean')
# The overlay begins with baseline symlinks. Never follow a symlink when writing.
if olean.is_symlink():
    olean.unlink()
olean.parent.mkdir(parents=True, exist_ok=True)
for name, source, output in [('dispatch-owner', path, olean), ('dispatch-consumer', consumer, None)]:
    command = [a.lake, 'env', 'bash', '-c',
               'export LEAN_PATH="$1:$LEAN_PATH"; shift; exec lean "$@"',
               'overlay', str(a.overlay.resolve()), '-DwarningAsError=true',
               '--root='+str(a.out.resolve())]
    if output is not None:
        command += ['-o', str(output.resolve())]
    command += [str(source.resolve())]
    with (a.logs / (name+'.log')).open('w') as log:
        subprocess.run(command, cwd=a.repo, stdout=log, stderr=subprocess.STDOUT, check=True)
    text = (a.logs / (name+'.log')).read_text()
    groups = re.findall(r'depends on axioms:\s*\[([^]]*)\]', text)
    assert groups, 'missing transitive audit'
    for group in groups:
        axioms = set(group.replace('\n', '').replace(' ', '').split(',')) - {''}
        assert axioms <= {'propext', 'Classical.choice', 'Quot.sound'}, axioms
print('Actual lowerPlan method-class dispatch with explicit receiver update and checked-suffix premise: PASS')
print('Remaining: discharge suffix, prepared-class and trailing assertion, whole compiler/runner.')
