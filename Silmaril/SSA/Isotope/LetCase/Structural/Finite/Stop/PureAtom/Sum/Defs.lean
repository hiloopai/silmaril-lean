module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Defs

/-! # Branch oracles for declared-pure sum results

A declared-pure call whose result type contains sums must be interpreted by a
function. A single function fixes one branch for every query, and fresh
nondeterministic replies are not functions, so neither separates both
branches faithfully. Instead the separating models form a family indexed by
a branch oracle `o : Φ → Code Φ → Bool`.

In the model `oracleModel pe o`, a declared-pure call `f` on an argument with
code `x` returns a value built deterministically from `f` and `x`:
- the atom at a position is `Code.app f pos`;
- the sum node at a position takes the left summand exactly when `o f pos`.
Here `pos` is the argument code tagged by the node's path. Equal queries,
same operator and same argument code, therefore always receive equal answers.
Every other call is a pending request, as in the code model.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε]

/-- Types generated from atoms, unit, products and binary sums. -/
def SumTy : Ty α → Prop
  | .base _ => True
  | .unit => True
  | .product A B => SumTy A ∧ SumTy B
  | .coprod A B => SumTy A ∧ SumTy B
  | .empty => False

/-- Every declared-pure primitive returns a sum-generated type. -/
def PureSum (pe : ε) : Prop :=
  ∀ f : Φ, IsPure pe f → SumTy (instrTrg (τ := Ty α) f)

/-- A branch oracle: for an operator and a tagged argument code, whether the
sum node takes its left summand. -/
abbrev Oracle (Φ : Type) := Φ → Code Φ → Bool

/-- The answer of a declared-pure call at a sum-generated type, decided by an
oracle at each sum node. Positions tag the argument code by the path. -/
def oracleValue (o : Oracle Φ) (f : Φ) : (T : Ty α) → Code Φ → Option (CVal α Φ T)
  | .base _, pos => some (Code.app f pos)
  | .unit, _ => some PUnit.unit
  | .product A B, pos =>
    (oracleValue o f A (.inl pos)).bind fun x => (oracleValue o f B (.inr pos)).map fun y => (x, y)
  | .coprod A B, pos =>
    if o f pos then (oracleValue o f A (.pair (.inl .unit) pos)).map Sum.inl
    else (oracleValue o f B (.pair (.inr .unit) pos)).map Sum.inr
  | .empty, _ => none

/-- In a branch body over `payload, y, Δ`, replace `y` by `inl payload`. -/
def knownInl {n : Nat} : Fin (n + 2) → Tm Empty Φ (n + 2) :=
  Fin.cases (.bv 0) (Fin.cases (.inl (.bv 0)) (fun i => .bv i.succ.succ))

/-- In a branch body over `payload, y, Δ`, replace `y` by `inr payload`. -/
def knownInr {n : Nat} : Fin (n + 2) → Tm Empty Φ (n + 2) :=
  Fin.cases (.bv 0) (Fin.cases (.inr (.bv 0)) (fun i => .bv i.succ.succ))

open Classical in
/-- Declared-pure calls answer by the oracle; every other call is pending. -/
noncomputable def oracleModel (pe : ε) (o : Oracle Φ) :
    Isotope.Semantics.InstructionModel (CVal α Φ) Φ (CObs α Φ) where
  eval f x :=
    if IsPure pe f then
      match oracleValue o f (instrTrg (τ := Ty α) f) (encode x) with
      | some v => pure v
      | none => pending f x
    else pending f x

/-- Run an exact derivation in an oracle model. -/
noncomputable def orun (pe : ε) (o : Oracle Φ) {n : Nat} {β : BoundCtx (Ty α) n}
    {t : Tm Empty Φ n} {A : Ty α} (d : Derivation Φ Γ₀ β t A)
    (ρ : Isotope.Semantics.BoundEnv (CVal α Φ) β) : CObs α Φ (CVal α Φ A) :=
  d.denote (CVal α Φ) (oracleModel pe o) (fun x => x.elim) ρ

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom
