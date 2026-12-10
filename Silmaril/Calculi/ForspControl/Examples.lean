module

public import Silmaril.Calculi.ForspControl.Let.Thms
meta import Silmaril.Calculi.ForspControl.Let.Defs

/-! # Executing compiled control flow on the shared Forsp machine -/

@[expose] public section
namespace Silmaril.Calculi.ForspControl.Examples

open Silmaril.Isotope

inductive Operation where
  | tick | zero | missing
  deriving Repr

/-- Track instruction calls in the world. The missing operation always fails. -/
def operation : Op Nat Operation Nat
  | .tick, .atom 0, s => some (.inl (.atom s), s + 1)
  | .tick, .atom (n + 1), s => some (.inr (.atom n), s + 1)
  | .zero, .atom n, s => some (boolean (n == 0), s + 1)
  | _, _, _ => none

def input (n : Nat) : LambdaSSA.Semantics.Env Nat := fun i => .atom (n + i)

/-- Observe only a successful return that preserves a sentinel stack suffix. -/
def execute (code : Code Nat Operation) (n : Nat) : Option (Value Nat × Nat) :=
  match Forsp.run rules (handler (input n) operation) 4000
      (.start (.list (prelude ++ code)) primitives [.sym .quote] 0) with
  | .done ⟨_, [.data (.val v), .sym .quote], s⟩ => some (v, s)
  | _ => none

/-- The outer binder must survive both the test and the nested binder.
The invalid operation lies on the unselected arm when the input is zero. -/
def conditional : Expr Nat Operation :=
  .bind (.lit (.atom 42)) (.ite (.op .zero (.var 1))
    (.bind (.lit .unit) (.var 1)) (.op .missing (.var 0)))

#guard execute (expr 0 conditional) 0 = some (.atom 42, 1)
#guard execute (expr 0 conditional) 1 = none

def vars : Morphism.IterSSA.Vars Unit 0 := ⟨fun _ => 0, Fin.elim0⟩

def swap : LetSeq.LocallyNameless.Tm Unit Operation 0 :=
  .let₂ (.pair (.fv ()) .unit) (.pair (.bv 0) (.bv 1))

def test : LetCase.LocallyNameless.Tm Unit Operation 0 :=
  .case (.op .tick (.fv ())) (.inr (.bv 0)) (.inl (.bv 0))

def body : LetIter.LocallyNameless.Tm Unit Operation 1 := .op .tick (.bv 0)

def countdown : LetIter.LocallyNameless.Tm Unit Operation 0 := .iter (.fv ()) body

#guard execute (letSeq swap vars) 7 = some (.pair .unit (.atom 7), 0)
#guard execute (letCase test vars) 0 = some (.inr (.atom 0), 1)
#guard execute (letCase test vars) 3 = some (.inl (.atom 2), 1)
#guard execute (letIter countdown vars) 3 = some (.atom 3, 4)

/-- The same code works for all counts. This proof uses the independent
source loop judgment, without reducing the Forsp evaluator. -/
private theorem ticks (free : Unit → Value Nat) (n s : Nat) :
    LetIter.Semantics.Loop (fun f a s b t => operation f a s = some (b, t))
      free Fin.elim0 body (.atom n) s (.atom (n + s)) (n + s + 1) := by
  induction n generalizing s with
  | zero => rw [Nat.zero_add]; exact .done (.op .bv rfl)
  | succ n ih => rw [Nat.succ_add_eq_add_succ]; exact .step (.op .bv rfl) (ih (s + 1))

theorem countdown_runs (n : Nat) :
    Returns (Forsp.graph (handler (input n) operation)) (letIter countdown vars)
      0 (.atom n) (n + 1) := by
  have loc : vars.Relates (fun _ => .atom n) Fin.elim0 (input n) :=
    ⟨fun _ => rfl, fun i => i.elim0⟩
  exact letIter_sound (handler_supports operation) loc (.iter .fv (ticks _ n 0))

/-- Entry pushes a temporary. Block one jumps backwards to block zero.
The latter reads the definition-site binder, never the caller's temporary.
Two nested CFGs strip three local labels from exit five. -/
def capture : LambdaSSA.Region Operation :=
  .let₁ (.var 0) (.cfg
    (.cfg (.let₁ .unit (.br 1 (.var 0))) 2 fun i =>
      if i.val = 0 then .br 5 (.pair (.var 0) (.var 1))
      else .br 0 (.inr (.var 0)))
    1 fun _ => .br 0 (.op .missing .unit))

#guard execute (region 0 capture) 17 = some (transfer 2 (.pair (.inr .unit) (.atom 17)), 0)

end Silmaril.Calculi.ForspControl.Examples
