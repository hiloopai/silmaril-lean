module

import Silmaril.SSA.IndexedLambdaSSA.Thms

/-!
# Regression cases for the public indexed λSSA and LetIter API

Import the umbrella so that `leanchecker --fresh` also replays the categorical
LetIter proofs reachable through the signature comparisons.
-/

namespace Silmaril.SSA.IndexedLambdaSSA.Checks

open Silmaril.Isotope

/-- Quoting an instruction signature preserves both endpoints and every effect. -/
example (p : Profile) (α ε : Type) (S : Silmaril.Isotope.Institution.InstrSig (Ty α) ε) :
    (Signatures.split p α ε).expand ((Signatures.split p α ε).quote S) = S :=
  (Signatures.split p α ε).expand_quote S

private def finite {k : Nat} : Spelling .indexed k := .indexed (.inl rfl)

example (a : Expr .unaryBinary Nat) :
    (Expr.tuple .unary (fun _ => a)).expand = a.expand := rfl

example (a : Fin 2 → Expr .mixed Nat) :
    (Expr.tuple (.indexed (.inr rfl)) a).expand = (Expr.tuple (.binary (by decide)) a).expand :=
  rfl

example (a : Fin 2 → Expr .mixed Nat) :
    Expr.tuple (.indexed (.inr rfl)) a ≠ Expr.tuple (.binary (by decide)) a := by
  intro h; cases h

example {τ : Type} [TypeFormers τ] [HasTy Nat τ] :
    Region.Typed [empty (τ := τ)] (Region.matchSum (Φ := Nat) finite (.var 0) Fin.elim0) [] :=
  .matchSum Fin.elim0 (.var rfl) (fun i => i.elim0)

example {τ : Type} [TypeFormers τ] [HasTy Nat τ] (A B C : τ) :
    Expr.Typed [B] (.inj (Φ := Nat) finite (1 : Fin 3) (.var 0)) (coprod A (coprod B C)) :=
  .inj (Fin.cases A (Fin.cases B (fun _ => C))) (.var rfl)

/-- The third arm reads an outer variable across a hidden sum binder. -/
private def third : Iter .indexed Empty Nat 1 :=
  .matchSum finite (.inj finite (2 : Fin 3) (.bv 0)) (fun _ : Fin 3 => .bv 1)

example : third.expand =
    .case (.inr (.inr (.bv 0))) (.bv 1) (.case (.bv 0) (.bv 2) (.bv 2)) := rfl

example : (third.subst (fun _ => .op 7 (.bv (0 : Fin 1)))).expand =
    .case (.inr (.inr (.op 7 (.bv 0)))) (.op 7 (.bv 1))
      (.case (.bv 0) (.op 7 (.bv 2)) (.op 7 (.bv 2))) := rfl

/-- A state recording primitive calls in reverse chronological order. -/
private def record (f : Nat) (_ : Value Unit) (s : List Nat) (v : Value Unit) (t : List Nat) :=
  v = .unit ∧ t = f :: s

private def twoCalls (a b : Nat) : Expr .indexed Nat :=
  .tuple finite (Fin.cases (.op a (.var 0)) (fun _ : Fin 1 => .op b (.var 0)))

private theorem recorded (a b : Nat) :
    Expr.Eval record (fun _ => .unit) (twoCalls a b) [] (.pair .unit .unit) [b, a] :=
  .pair (.op .var ⟨rfl, rfl⟩) (.op .var ⟨rfl, rfl⟩)

private theorem deterministic : LambdaSSA.Semantics.InstrDeterministic record :=
  fun _ _ _ _ _ _ _ h h' => ⟨h.1.trans h'.1.symm, h.2.trans h'.2.symm⟩

/-- Swapping the computations changes the trace even though both values are units. -/
example : ¬ Expr.Eval record (fun _ => .unit) (twoCalls 1 0) [] (.pair .unit .unit) [1, 0] := by
  intro h
  have bad := (LambdaSSA.Semantics.Tm.Eval.deterministic deterministic (recorded 1 0) h).2
  cases bad

/-- Swapping computed fields preserves the trace. -/
example : Expr.Eval record (fun _ => .unit)
    (Expr.permuteProd finite finite (Equiv.swap (0 : Fin 2) 1) (twoCalls 0 1))
    [] (.pair .unit .unit) [1, 0] :=
  Expr.eval_permuteProd finite finite _ (fun _ => .unit) (recorded 0 1)

private def testLoop (f : Bool) := SCF.wrap (.op f (.bv 0) : LetIter.LocallyNameless.Tm Empty Bool 1)

example : SCF.validateIter (testLoop true) (Iter.quote .indexed (testLoop true).lower) = true :=
  SCF.validateIter_quote _ _

example : SCF.validateIter (testLoop true) (Iter.quote .mixed (testLoop false).lower) ≠ true := by
  rw [ne_eq, SCF.validateIter_iff, Iter.expand_quote]
  intro h; cases h

example : SCF.validateRegion (testLoop true)
    ((Observations.scopedSplit .mixed Bool 1 1).quote (testLoop true).compile) = true :=
  SCF.validateRegion_quote _ _

example : SCF.validateRegion (testLoop true)
    ((Observations.scopedSplit .unaryBinary Bool 1 1).quote (testLoop false).compile) ≠ true := by
  rw [ne_eq, SCF.validateRegion_iff, (Observations.scopedSplit .unaryBinary Bool 1 1).expand_quote]
  intro h; cases h

end Silmaril.SSA.IndexedLambdaSSA.Checks
