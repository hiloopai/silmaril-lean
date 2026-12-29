#!/usr/bin/env python3
"""Check a bounded ordered hook recognizer from source, with no proof inputs.

Requires public pinned dependencies to be built. All generated material stays
in fresh external scratch roots. The byte-to-AST link is not proved.
"""
import argparse
import ast
import hashlib
from pathlib import Path
import re
import subprocess
import sys

def method_additions(stmt_index, scope_index, methods, lowering_indices):
    count=len(methods)
    arities={"__prepare__":2,"__new__":4,"__init__":4}
    extra='''
 open Compile.Closure.Body
 set_option maxRecDepth 100000
 set_option maxHeartbeats 0
 macro "methods_rfl" : tactic => `(tactic| run_tac
   Lean.withoutExporting <| Lean.Meta.withTransparency .all do
     Lean.Elab.Tactic.evalTactic (← `(tactic| rfl)))
 macro "methods_true" : tactic => `(tactic| run_tac
   Lean.withoutExporting <| Lean.Meta.withTransparency .all do
     Lean.Elab.Tactic.closeMainGoal `kernelBool (← Lean.Meta.mkEqRefl (Lean.mkConst ``Bool.true)))
 @[expose] public def replayClassTree := Source.replayTree.children[SCOPE_INDEX]?.getD Source.replayTree
 @[expose] public def replayClassBody : List Source.Stmt := replaySelectBody Source.replayInputSource.body [STMT_INDEX]
 public theorem replayChildren : replayClassTree.children = [CHILDREN_LIST] := by methods_rfl
 '''
    for i in range(count):
        inp='replayClassBody' if i==0 else f'replayMethodSource{i-1}.after'
        extra+=f'''@[expose] public def replayMethodSource{i} : ClassMethodSource {inp} := by
   run_tac
     Lean.withoutExporting <| Lean.Meta.withTransparency .all do
       let e ← Lean.Elab.Term.elabTerm (← `((classMethod? {inp}).get (by methods_true))) none
       Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
       Lean.Elab.Tactic.closeMainGoal `source (← Lean.Meta.reduce (← Lean.instantiateMVars e))
 public theorem replayMethodSource{i}Eq : classMethod? {inp} = some replayMethodSource{i} := by methods_rfl
 '''
    for i, method in enumerate(methods):
        name=method.name
        extra+=f'''public theorem replayName{i} : replayMethodSource{i}.name = "{name}" := by methods_rfl
 public theorem replayBefore{i} : replayMethodSource{i}.before = [] := by methods_rfl
 public theorem replayLength{i} : replayMethodSource{i}.parameters.length = {len(method.args.args) + len(method.args.posonlyargs) + 1} := by methods_rfl
 public theorem replayLast{i} : (replayMethodSource{i}.parameters.getLast?.map (·.kind)) = some .varKeyword := by methods_rfl
 public theorem replayGuard{i} :
     ((replayHookTree{i}.scope.context.path != replayClassTree.scope.context.path ++ [{i}]) ||
       replayHookTree{i}.scope.context.kind != .function || !replayHookTree{i}.children.isEmpty ||
       (Compile.Closure.frameLayout replayHookTree{i}.scope).captures != 0 ||
       replayClassTree.scope.access "{name}" != some .className ||
       (["__class__", "__classcell__", "__classdict__", "super"].any fun key => (replayHookTree{i}.scope.access key).isSome)) = false := by methods_rfl
 @[expose] public def replayFormals{i} : Parameters (Compile.Closure.frameLayout replayHookTree{i}.scope) × Option String := by
   run_tac
     Lean.withoutExporting <| Lean.Meta.withTransparency .all do
       let e ← Lean.Elab.Term.elabTerm (← `((hookFormals? {arities[name]} replayHookTree{i}.scope replayMethodSource{i}.parameters).get (by methods_true))) none
       Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
       Lean.Elab.Tactic.closeMainGoal `formals (← Lean.Meta.reduce (← Lean.instantiateMVars e))
 public theorem replayFormals{i}Eq : hookFormals? {arities[name]} replayHookTree{i}.scope replayMethodSource{i}.parameters = some replayFormals{i} := by methods_rfl
 '''
    extra+='public theorem replayFinal : replayMethodSourceLAST_INDEX.after = [] := by methods_rfl\n'
    # Backward composition; do not compute or specialize method data by hand.
    for i in reversed(range(count)):
        inp='replayClassBody' if i==0 else f'replayMethodSource{i-1}.after'
        # all helpers kept at their definition site; source/frame aliases remain named.
        # Produce typed result data through the checked recognizer equality.
        extra+=f'''@[expose] public def replayHooks{i} : Class.Assignments layout × List HookBody := by
   run_tac
     Lean.withoutExporting <| Lean.Meta.withTransparency .all do
       let original ← Lean.Elab.Tactic.getMainGoal
       let ty ← original.getType
       let value ← Lean.Meta.mkFreshExprMVar ty
       let hook := Lean.mkIdent ``hookBodies?
       let lhs ← Lean.Elab.Term.elabTerm (← `($hook:ident replayClassTree {3-i} {i} {inp})) none
       let goal ← Lean.Meta.mkFreshExprMVar (← Lean.Meta.mkEq lhs (← Lean.Meta.mkAppM ``some #[value]))
       Lean.Elab.Tactic.setGoals [goal.mvarId!]
 '''
        # quoted compound proof from source-independent generated syntax
        extra+=f'''      Lean.Elab.Tactic.evalTactic (← `(tactic| have code : (lowerBodyWith replayHookTree{i} true 0 replayMethodSource{i}.body).toOption.unattach = some replayLower{i}.val := by
         change (lowerBodyWith replayHookTree{i} true 0 replayHookBody{i}).toOption.unattach = some replayLower{i}.val
         rw [replayLower{i}Eq]
         rfl))
       let hook := Lean.mkIdent ``hookBodies?
       let shape := Lean.mkIdent ``hookShape?
       let assignments := Lean.mkIdent ``assignments?
 {("      let suffix := Lean.mkIdent ``replayHooks"+str(i+1)+"Eq") if i<count-1 else ""}
       Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $hook:ident))
       Lean.Elab.Tactic.evalTactic (← `(tactic| simp [ replayChildren, replayMethodSource{i}Eq, replayName{i}, replayBefore{i}, replayLength{i}, replayLast{i}, replayFormals{i}Eq{", replayFinal" if i==count-1 else ""}, $shape:ident, $assignments:ident{', $suffix:ident' if i<count-1 else ''}]))
       Lean.Elab.Tactic.evalTactic (← `(tactic| constructor))
       Lean.Elab.Tactic.evalTactic (← `(tactic| decide))
       Lean.Elab.Tactic.evalTactic (← `(tactic| rw [code]))
       Lean.Elab.Tactic.evalTactic (← `(tactic| rfl))
       original.assign (← Lean.Meta.reduce (← Lean.instantiateMVars value) false true true)
       Lean.Elab.Tactic.setGoals []
 private theorem replayHooks{i}Eq : hookBodies? replayClassTree {3-i} {i} {inp} = some replayHooks{i} := by
   have code : (lowerBodyWith replayHookTree{i} true 0 replayMethodSource{i}.body).toOption.unattach = some replayLower{i}.val := by
     change (lowerBodyWith replayHookTree{i} true 0 replayHookBody{i}).toOption.unattach = some replayLower{i}.val
     rw [replayLower{i}Eq]
     rfl
   unfold hookBodies?
   simp [replayChildren, replayMethodSource{i}Eq, replayName{i}, replayBefore{i}, replayLength{i}, replayLast{i}, replayFormals{i}Eq{", replayFinal" if i==count-1 else ""}, hookShape?, assignments?{', replayHooks'+str(i+1)+'Eq' if i<count-1 else ''}]
   constructor
   · decide
   · rw [code]
     methods_rfl
 '''
    extra+='''
 @[expose] public def replayClassName : String := match (show Option Source.Stmt from Source.replayInputSource.body[STMT_INDEX]?) with
   | some (.classDef name _ _ _ _ _) => name | _ => ""
 @[expose] public def replayClassBases : List Source.Expr := match (show Option Source.Stmt from Source.replayInputSource.body[STMT_INDEX]?) with
   | some (.classDef _ bases _ _ _ _) => bases | _ => []
 @[expose] public def replayBase : String := match replayClassBases with
   | [.name name] => name | _ => ""
 public theorem replayClassGuard : Class.reserved replayClassName = false := by
   apply String.startsWith_string_eq_false_iff.mpr
   decide
 public theorem replayChildFound : Source.replayTree.children[SCOPE_INDEX]? = some replayClassTree := by methods_rfl
 public theorem replayChildLocated : replayClassTree.scope.context.path = Source.replayTree.scope.context.path ++ [SCOPE_INDEX] := by methods_rfl
 public theorem replayMethodFreeRejected : define? Source.replayTree.scope replayClassTree.scope replayClassName replayClassBases replayClassBody [] = none := by
   change define? _ _ _ _ (.functionDef replayMethodSource0.name replayMethodSource0.parameters replayMethodSource0.body [] none :: replayMethodSource0.after) [] = none
   apply define_functionDef
 public theorem replayOrdinaryRejected : defineMethod? Source.replayTree.scope replayClassTree replayClassName replayClassBases replayClassBody = none := by
   simp [defineMethod?, replayChildren]
 @[expose] public def replayHookClass : HookClass := ⟨replayClassName, .readGlobal replayBase, replayHooks0.1, replayHooks0.2⟩
 private theorem replayHookClassEq : defineHooks? Source.replayTree.scope replayClassTree replayClassName replayClassBases replayClassBody = some replayHookClass := by
   simp [defineHooks?, replayClassBases, replayClassGuard, replayHooks0Eq]
   methods_rfl
 public theorem replayMethodsEq : defineMethods? Source.replayTree.scope replayClassTree replayClassName replayClassBases replayClassBody = some (.hooks replayHookClass) := by
   simp only [defineMethods?, replayOrdinaryRejected, replayHookClassEq]
   rfl
 public theorem replayHookOrder : replayHookClass.hooks.map HookBody.kind = [KIND_LIST] := by methods_rfl
public theorem replayHookPaths : replayHookClass.hooks.map HookBody.path = (replayClassTree.children.map (fun method => method.scope.context.path)) := by methods_rfl
#print axioms replayMethodsEq
#print axioms replayHookOrder
#print axioms replayHookPaths
 '''
    for prefix in ['replayHookTree','replayHookBody','replayLower']:
        for local, global_index in enumerate(lowering_indices):
            extra=extra.replace(prefix+str(local),prefix+'INDEXPLACEHOLDER'+str(local))
        for local, global_index in enumerate(lowering_indices):
            extra=extra.replace(prefix+'INDEXPLACEHOLDER'+str(local),prefix+str(global_index))
    return (extra.replace('SCOPE_INDEX',str(scope_index)).replace('STMT_INDEX',str(stmt_index))
    .replace('LAST_INDEX',str(count-1)).replace('KIND_LIST',','.join({'__prepare__':'.prepare','__new__':'.allocate','__init__':'.initialize'}[m.name] for m in methods)).replace('CHILDREN_LIST',','.join('replayHookTree'+str(i) for i in lowering_indices)))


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
lowering_index = 0
hook_names = {'__prepare__', '__new__', '__init__'}
for statement_index, statement in enumerate(module.body):
    if isinstance(statement, ast.ClassDef):
        methods = [x for x in statement.body if isinstance(x, ast.FunctionDef)]
        indices = list(range(lowering_index, lowering_index + len(methods)))
        if (2 <= len(methods) <= 3 and all(x.name in hook_names for x in methods)
        and len(methods) == len(statement.body)
        and len(statement.bases) == 1 and isinstance(statement.bases[0], ast.Name)
        and all(not x.decorator_list and not x.returns and x.args.kwarg
        and not x.args.vararg and not x.args.kwonlyargs
        and not x.args.defaults for x in methods)):
            selected.append((statement_index, scope_index, methods, indices))
        lowering_index += len(methods)
    if isinstance(statement, (ast.FunctionDef, ast.ClassDef)):
        scope_index += 1
if len(selected) != 1:
    p.error('require exactly one supported hook class: 2–3 contiguous undecorated '
            'hook methods, one named base, positional formals plus **kwargs')
subprocess.run([sys.executable, '-IB', str(a.repo / 'scripts/check-python-hook-lowering.py'),
'--repo', str(a.repo), '--source', str(a.source), '--sha256', a.sha256,
'--out', str(a.out), '--overlay', str(a.overlay), '--logs', str(a.logs),
'--lake', a.lake], check=True)
relative = Path('Silmaril/Languages/Python/Compile/ModuleEntry/Functions/ModuleClass/Defs.lean')
original = (a.repo / relative).read_text()
footer = 'end Silmaril.Languages.Python.Compile.ModuleEntry.Functions.ModuleClass\n'
assert original.endswith(footer)
scaffolding = method_additions(*selected[0])
# No executable definitions or original attributes are changed. Only meta/proof
# imports and new scratch declarations are added to the original owner prefix.
staged = original[:-len(footer)].replace('module\n', 'module\npublic meta import Lean\n'
    'public import Init.Data.String.Lemmas.Pattern.TakeDrop.String\n', 1) + scaffolding + footer
path = a.out / relative
path.parent.mkdir(parents=True, exist_ok=True)
path.write_text(staged)
consumer = a.out / 'MethodConsumer.lean'
consumer.write_text('''module
public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.ModuleClass.Defs
open Silmaril.Languages.Python.Compile.ModuleEntry.Functions.ModuleClass
#check replayMethodsEq
#check replayHookOrder
#check replayHookPaths
#check replayChildFound
#check replayChildLocated
#check replayMethodFreeRejected
#print axioms replayMethodFreeRejected
#print axioms replayMethodsEq
''')
olean = a.overlay / relative.with_suffix('.olean')
# The overlay begins with baseline symlinks. Never follow a symlink when writing.
if olean.is_symlink():
    olean.unlink()
olean.parent.mkdir(parents=True, exist_ok=True)
for name, source, output in [('method-owner', path, olean), ('method-consumer', consumer, None)]:
    command = [a.lake, 'env', 'bash', '-c',
    'export LEAN_PATH="$1:$LEAN_PATH"; shift; exec lean "$@"',
    'overlay', str(a.overlay.resolve()), '-DwarningAsError=true', '--root='+str(a.out.resolve())]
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
print('Actual ordered defineMethods? = some (.hooks result): owner + downstream consumer passed')
print('Remaining: dependent module dispatch, whole compiler/runner source-only certificates.')
