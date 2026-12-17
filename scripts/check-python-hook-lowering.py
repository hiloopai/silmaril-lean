#!/usr/bin/env python3
"""Generate and kernel-check bounded class-method body certificates from supplied source.

No fixture or proof inputs are bundled. The source digest is mandatory. Parsing
and source-to-AST emission are external to the kernel; certificates start at the
emitted AST. This checks hook-body lowering only, NOT method recognition or the
whole compiler/runner. At most one ordinary attribute store per method is
supported; other unsupported lowering fails the Lean build, never admits input.
Only fresh external scratch roots are written. No library owner is edited.
"""
import argparse
import ast
import hashlib
import json
from pathlib import Path
import runpy
import re
import subprocess

p = argparse.ArgumentParser(description=__doc__)
p.add_argument('--repo', type=Path, default=Path(__file__).resolve().parents[1])
p.add_argument('--source', type=Path, required=True)
p.add_argument('--sha256', required=True)
p.add_argument('--out', type=Path, required=True)
p.add_argument('--overlay', type=Path, required=True)
p.add_argument('--logs', type=Path, required=True)
p.add_argument('--lake', default='lake')
a = p.parse_args()
source = a.source.read_bytes()
if len(a.sha256) != 64 or hashlib.sha256(source).hexdigest() != a.sha256:
    p.error('source SHA-256 mismatch; nothing generated')
BASE = a.repo.resolve()
OUT = a.out.resolve()
overlay = a.overlay.resolve()
if OUT.exists() or overlay.exists() or OUT == overlay or BASE in OUT.parents or BASE in overlay.parents:
    p.error('distinct fresh scratch roots outside the checkout are required')
if a.logs.resolve() == BASE or BASE in a.logs.resolve().parents:
    p.error('logs, including possible generated diagnostics, must stay outside the checkout')
    # Hash refusal precedes scratch creation and parser/emitter execution.
OUT.mkdir(parents=True)
overlay.mkdir(parents=True)
a.logs.mkdir(parents=True, exist_ok=True)
text=source.decode(); parsed=ast.parse(text)
emit=runpy.run_path(str(BASE/'tools/python-source/source_ast.py'))['emit']
expression=emit(parsed,text).split('public def pythonSource : Module :=',1)[1]
r=Path('Silmaril/Languages/Python/Source/Scope/Defs.lean'); original=(BASE/r).read_text(); end='end Silmaril.Languages.Python.Source\n'
extra='''
set_option maxHeartbeats 0
set_option maxRecDepth 100000
@[expose] public def replayInputSource : Module := REPLACE_AST
@[expose] public def replayLexical : LexicalTree := by
  run_tac
    Lean.withoutExporting <| Lean.Meta.withTransparency .all do
      let e ← Lean.Elab.Term.elabTerm (← `((collectLexical replayInputSource).toOption.get (by rfl))) none
      Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
      let e ← Lean.instantiateMVars e
      Lean.Elab.Tactic.closeMainGoal `reify (← Lean.Meta.reduce e false true true)
@[expose] public def replayTree : ScopeTree := by
  run_tac
    Lean.withoutExporting <| Lean.Meta.withTransparency .all do
      let e ← Lean.Elab.Term.elabTerm (← `(((inferLexical replayLexical).toOption.get (by rfl)).val)) none
      Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
      let e ← Lean.instantiateMVars e
      Lean.Elab.Tactic.closeMainGoal `reify (← Lean.Meta.reduce e false true true)
public theorem replayAnalyzed : analyze replayInputSource = .ok replayTree := by rfl
#print axioms replayAnalyzed
'''.replace('REPLACE_AST',expression)
assert original.endswith(end), 'unexpected owner footer'
p=OUT/r;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(original[:-len(end)].replace('module\n','module\npublic meta import Lean\n',1)+extra+end)
r=Path('Silmaril/Languages/Python/Compile/Closure/Body/Defs.lean');original=(BASE/r).read_text();end='end Silmaril.Languages.Python.Compile.Closure.Body\n'
extra='''
set_option maxHeartbeats 0
set_option maxRecDepth 100000
@[expose] public def replaySelectTree (tree : Source.ScopeTree) (path : List Nat) : Source.ScopeTree :=
  path.foldl (fun node index => node.children[index]?.getD node) tree
@[expose] public def replaySelectBody (body : List Source.Stmt) (path : List Nat) : List Source.Stmt :=
  path.foldl (fun (body : List Source.Stmt) (index : Nat) => match body[index]? with
    | some (.classDef _ _ nested _ _ _) | some (.functionDef _ _ nested _ _) => nested
    | _ => []) body
@[expose] public def replayDrop {α : Type} : Nat → List α → List α
  | 0, xs => xs
  | _ + 1, [] => []
  | n + 1, _ :: xs => replayDrop n xs
macro "replay_rfl" : tactic => `(tactic| run_tac
  Lean.withoutExporting <| Lean.Meta.withTransparency .all do
    Lean.Elab.Tactic.evalTactic (← `(tactic| rfl)))
macro "replay_true" : tactic => `(tactic| run_tac
  Lean.withoutExporting <| Lean.Meta.withTransparency .all do
    Lean.Elab.Tactic.closeMainGoal `kernelBool (← Lean.Meta.mkEqRefl (Lean.mkConst ``Bool.true)))
private theorem replayMutation (scope : Source.Scope) (name field : String) (value : Source.Expr)
    (ordinary : field ≠ "__dict__") (allowed : Class.reserved field = false) :
    mutation? scope true (.assignTargets [.attribute (.name name) field] value) =
      (do let value ← mutationOperand? scope true value
          let receiver ← mutationOperand? scope true (.name name)
          pure (.storeAttribute receiver field value)) := by simp [mutation?, allowed]
'''
# Enumerate direct class methods and supported mutations from the supplied AST.
def reify(name, ty, call, proof):
    quoted = "\n".join(("      let equation := Lean.mkIdent (Lean.Name.str ``lowerOrdinaryBody \"eq_def\")\n      Lean.Elab.Tactic.evalTactic (← `(tactic| simp only [suffix, $equation:ident]))" if "lowerOrdinaryBody.eq_def" in line else "      Lean.Elab.Tactic.evalTactic (← `(tactic| " + line.strip() + "))") for line in proof.splitlines())
    return f"""@[expose] public def {name} : {ty} := by
  run_tac
    Lean.withoutExporting <| Lean.Meta.withTransparency .all do
      let original ← Lean.Elab.Tactic.getMainGoal
      let ty ← original.getType
      let value ← Lean.Meta.mkFreshExprMVar ty
      let lhs ← Lean.Elab.Term.elabTerm (← `({call})) none
      let rhs ← Lean.Meta.mkAppOptM ``Except.ok #[some (Lean.mkConst ``Error), some ty, some value]
      let goal ← Lean.Meta.mkFreshExprMVar (← Lean.Meta.mkEq lhs rhs)
      Lean.Elab.Tactic.setGoals [goal.mvarId!]
{quoted}
      original.assign (← Lean.Meta.reduce (← Lean.instantiateMVars value))
      Lean.Elab.Tactic.setGoals []
public theorem {name}Eq : {call} = .ok {name} := by
  {proof}
#print axioms {name}Eq
"""
sc=0;count=0
for si,node in enumerate(parsed.body):
    if isinstance(node,(ast.ClassDef,ast.FunctionDef,ast.AsyncFunctionDef)):
        if isinstance(node,ast.ClassDef):
            mc=0
            for mi,method in enumerate(node.body):
                if isinstance(method,(ast.FunctionDef,ast.AsyncFunctionDef,ast.ClassDef)):
                    if isinstance(method,ast.FunctionDef):
                        i=count; tree=f'replayHookTree{i}'; body=f'replayHookBody{i}'
                        extra+=f"""@[expose] public def {tree} := replaySelectTree Source.replayTree [{sc},{mc}]
@[expose] public def {body} : List Source.Stmt := by
  run_tac
    Lean.withoutExporting <| Lean.Meta.withTransparency .all do
      let e ← Lean.Elab.Term.elabTerm (← `(replaySelectBody Source.replayInputSource.body [{si},{mi}])) none
      Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
      Lean.Elab.Tactic.closeMainGoal `body (← Lean.Meta.reduce (← Lean.instantiateMVars e))
"""
                        stores=[(pos,st.targets[0]) for pos,st in enumerate(method.body) if isinstance(st,ast.Assign) and len(st.targets)==1 and isinstance(st.targets[0],ast.Attribute) and isinstance(st.targets[0].value,ast.Name)]
                        if len(stores)>1: raise ValueError('bounded generator supports at most one attribute store per method')
                        proof='replay_rfl'
                        if stores:
                            pos,target=stores[0]; field=target.attr
                            if field.startswith('__'): raise ValueError('reserved attribute store outside bounded generator')
                            fieldlit=json.dumps(field, ensure_ascii=False)
                            extra+=f"""@[expose] public def replayStore{i} : String × String × Source.Expr :=
  match (show Option Source.Stmt from {body}[{pos}]?) with
  | some (.assignTargets [.attribute (.name name) field] value) => (name, field, value)
  | _ => ("", "", .none_)
@[expose] public def replayOperands{i} : Option (Class.Mutation (Expr (frameLayout {tree}.scope))) := do
  let value ← mutationOperand? {tree}.scope true replayStore{i}.2.2
  let receiver ← mutationOperand? {tree}.scope true (.name replayStore{i}.1)
  pure (.storeAttribute receiver replayStore{i}.2.1 value)
@[expose] public def replayMut{i} : Class.Mutation (Expr (frameLayout {tree}.scope)) := by
  run_tac
    Lean.withoutExporting <| Lean.Meta.withTransparency .all do
      let e ← Lean.Elab.Term.elabTerm (← `(replayOperands{i}.get (by replay_true))) none
      Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
      Lean.Elab.Tactic.closeMainGoal `mutation (← Lean.Meta.reduce (← Lean.instantiateMVars e))
public theorem replayRecognized{i} : mutation? {tree}.scope true ({body}[{pos}]?.getD .pass) = some replayMut{i} := by
  have guard : Class.reserved replayStore{i}.2.1 = false := by
    change Class.reserved {fieldlit} = false
    apply String.startsWith_string_eq_false_iff.mpr
    decide
  have ordinary : replayStore{i}.2.1 ≠ "__dict__" := by change {fieldlit} ≠ "__dict__"; decide
  change mutation? {tree}.scope true (.assignTargets [.attribute (.name replayStore{i}.1) replayStore{i}.2.1] replayStore{i}.2.2) = _
  rw [replayMutation _ _ _ _ ordinary guard]
  replay_rfl
"""
                            tail=f'replayDrop {pos+1} {body}'; call=f'lowerBodyWith {tree} true 0 ({tail})';ty=f'{{target // Translation {tree} 0 ({tail}) target}}'
                            extra+=reify(f'replayTail{i}',ty,call,'replay_rfl')
                            extra+=f"""public theorem replaySuffix{i} : lowerBodyWith {tree} true 0 (replayDrop {pos} {body}) =
    .ok ⟨.mutate replayMut{i} replayTail{i}.val, .mutate replayRecognized{i} replayTail{i}.property⟩ := by
  apply lowerBodyWith_assignAttribute_of_mutation
  · rfl
  · exact replayRecognized{i}
  · exact replayTail{i}Eq
"""
                            unfold = "suffix, lowerOrdinaryBody.eq_def" if pos else "suffix"
                            proof=f"""have ordinary : {tree}.scope.context.containsYield = false := by rfl
  have suffix := replaySuffix{i}
  dsimp only [{body}, replayDrop] at suffix ⊢
  simp only [lowerBodyWith, ordinary, dite_true] at suffix ⊢
  simp only [{unfold}]
  replay_rfl"""
                        extra+=reify(f'replayLower{i}',f'{{target // Translation {tree} 0 {body} target}}',f'lowerBodyWith {tree} true 0 {body}',proof)
                        count+=1
                    mc+=1
        sc+=1
assert original.endswith(end), 'unexpected owner footer'
p=OUT/r;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(original[:-len(end)].replace('module\n','module\npublic meta import Lean\npublic import Init.Data.String.Lemmas.Pattern.TakeDrop.String\n',1)+extra+end)
print('generated hook obligations:',count)

if not count:
    raise SystemExit('no supported direct class methods; no acceptance claim')
subprocess.run(['cp', '-asn', str(BASE / '.lake/build/lib/lean') + '/.', str(overlay) + '/'], check=True)
for module in ['Source/Scope/Defs', 'Compile/Closure/Body/Defs']:
    relative = Path('Silmaril/Languages/Python') / module
    output = (overlay / relative).with_suffix('.olean')
    output.parent.mkdir(parents=True, exist_ok=True)
    if output.is_symlink():
        output.unlink()
    with (a.logs / (module.replace('/', '_') + '.log')).open('w') as log:
        subprocess.run([a.lake, 'env', 'bash', '-c',
                        'export LEAN_PATH="$1:$LEAN_PATH"; shift; exec lean "$@"',
                        'overlay', str(overlay), '-DwarningAsError=true', '--root=' + str(OUT),
                        '-o', str(output), str((OUT / relative).with_suffix('.lean'))],
        cwd=BASE, stdout=log, stderr=subprocess.STDOUT, check=True)
consumer = OUT / 'HookConsumer.lean'
consumer.write_text('module\npublic import Silmaril.Languages.Python.Compile.Closure.Body.Defs\n'
+ 'open Silmaril.Languages.Python\nopen Compile.Closure.Body\n'
+ '#print axioms Source.replayAnalyzed\n'
+ ''.join(f'theorem checkedHook{i} : lowerBodyWith replayHookTree{i} true 0 replayHookBody{i} = .ok replayLower{i} := replayLower{i}Eq\n#print axioms checkedHook{i}\n' for i in range(count)))
with (a.logs / 'consumer-audit.log').open('w') as log:
    subprocess.run([a.lake, 'env', 'bash', '-c',
                    'export LEAN_PATH="$1:$LEAN_PATH"; shift; exec lean "$@"',
                    'overlay', str(overlay), '-DwarningAsError=true', str(consumer)],
    cwd=BASE, stdout=log, stderr=subprocess.STDOUT, check=True)
allowed_axioms = {'propext', 'Classical.choice', 'Quot.sound'}
for path in a.logs.glob('*.log'):
    for group in re.findall(r'depends on axioms:\s*\[([^]]*)\]', path.read_text()):
        unexpected = set(group.replace('\n', '').replace(' ', '').split(',')) - allowed_axioms - {''}
        if unexpected:
            raise SystemExit(f'disallowed axioms in {path}: {sorted(unexpected)}')
print(f'{count} checked lowering equations + downstream consumer passed')
print('Remaining: method recognition, dependent dispatch, full compiler and concrete runner certificates.')
print('No byte-to-AST soundness or additional runtime profile claim.')
