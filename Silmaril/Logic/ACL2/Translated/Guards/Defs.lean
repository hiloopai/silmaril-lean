module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

/-!
Guarded execution and guard obligations for checked translated terms.

This is a separate layer: total evaluation (`Checked.eval`) and `Books` admission are unchanged.
A `GuardTable` supplies a Boolean guard for every callee. Guarded execution evaluates a term as
ACL2 execution would, checking each callee's guard on its actual arguments, and stops with `none`
at the first violated guard. Only the IF branch selected by the test is executed.

`obligation` checks the guard conditions a term needs in one environment. The test of an IF is always needed. Each
branch is needed only under the test outcome that selects it. The actuals of a closed lambda are
needed in the outer environment, and the body is needed in the environment that binds the formals
to the actuals' values. A call needs its actuals and its own guard on their values.
-/

namespace Silmaril.Logic.ACL2.Translated.Guards

open Standard

/-- Guards for the built-in primitives and the declared external functions. -/
structure GuardTable (S : Signature) where
  primitive : Primitive → (Fin 2 → Object) → Bool
  external : ∀ {n}, S.Symbol n → (Fin n → Object) → Bool

variable {S : Signature}

def guardOf (G : GuardTable S) {name : Name} {n : Nat} : Callee S name n → (Fin n → Object) → Bool
  | .primitive op _ binary, args => G.primitive op fun i => args (i.cast binary.symm)
  | .external declared, args => G.external ⟨name, declared⟩ args

mutual
  /-- Execution that checks each callee's guard, evaluating only the selected IF branch. -/
  def guarded (M : Interpretation S) (G : GuardTable S) {scope : List Name}
      (env : Fin scope.length → Object) : {raw : Raw} → Checked S scope raw → Option Object
    | _, .var slot _ => some (env slot)
    | _, .quote value _ => some value
    | _, .ite test yes no => do
        if (← guarded M G env test) = Object.nil then guarded M G env no else guarded M G env yes
    | _, .call callee args => do
        let values ← guardedArgs M G env args
        if guardOf G callee values then some (callee.eval M values) else none
    | _, .lambda _ arity body args => do
        let values ← guardedArgs M G env args
        guarded M G (fun i => values (i.cast arity)) body

  def guardedArgs (M : Interpretation S) (G : GuardTable S) {scope : List Name}
      (env : Fin scope.length → Object) : {raw : RawArgs} → CheckedArgs S scope raw →
      Option (Fin raw.arity → Object)
    | _, .nil => some Fin.elim0
    | _, .cons head tail => do
        return Fin.cases (← guarded M G env head) (← guardedArgs M G env tail)
end

mutual
  /-- Check the guard conditions of a term in one environment, conditional at IF branches. -/
  def obligation (M : Interpretation S) (G : GuardTable S) {scope : List Name}
      (env : Fin scope.length → Object) : {raw : Raw} → Checked S scope raw → Bool
    | _, .var _ _ => true
    | _, .quote _ _ => true
    | _, .ite test yes no =>
        obligation M G env test &&
          if test.eval M env = Object.nil then obligation M G env no else obligation M G env yes
    | _, .call callee args => obligationArgs M G env args && guardOf G callee (args.eval M env)
    | _, .lambda _ arity body args =>
        obligationArgs M G env args && obligation M G (fun i => args.eval M env (i.cast arity)) body

  def obligationArgs (M : Interpretation S) (G : GuardTable S) {scope : List Name}
      (env : Fin scope.length → Object) : {raw : RawArgs} → CheckedArgs S scope raw → Bool
    | _, .nil => true
    | _, .cons head tail => obligation M G env head && obligationArgs M G env tail
end

/-- Verified guards of a definition: the guard's own obligations hold, and the body's hold
wherever the guard is non-NIL. -/
def Verified (M : Interpretation S) (G : GuardTable S) {formals : List Name} {guardRaw bodyRaw : Raw}
    (guard : Checked S formals guardRaw) (body : Checked S formals bodyRaw) : Prop :=
  ∀ env : Fin formals.length → Object,
    obligation M G env guard = true ∧ (guard.eval M env ≠ Object.nil → obligation M G env body = true)

end Silmaril.Logic.ACL2.Translated.Guards
