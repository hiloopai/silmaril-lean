module

public import Silmaril.Logic.Lem.ToIsabelle.Recursion
public import Silmaril.Logic.Lem.ToIsabelle.Indreln
public import Silmaril.Logic.Lem.Recursion.Examples
public import Silmaril.Logic.Lem.Indreln.Examples.Thms

@[expose] public section

/-! # Mutual recursion and a relation over a nominal type -/

namespace Silmaril.Logic.Lem.ToIsabelle.Examples

open Core

section Mutual

open Recursion.Examples

attribute [local instance] TypeModel.unit

/-- Isabelle's four closed clauses determine both unary functions. -/
theorem parity_unique (N : Model (Data.fragment.sum paritySig.fragment))
    (old : N.reduct Hom.left = Data.model)
    (valid : ∀ e ∈ parity.isabelleEquations, e.holds (expand ⟨TypeModel.unit, N.sum Recursion.builtinModel⟩))
    (δ : TyEnv 0) :
    paritySig.table (N.reduct Hom.right) δ = parityImpl δ := by
  rw [(recursive_extension parity N Data.model
    (parity.structural_total parity_checked Data.model)).mpr ⟨old, valid⟩]
  exact parity_eq δ

theorem parity_exists : ∃ N : Model (Data.fragment.sum paritySig.fragment),
    N.reduct Hom.left = Data.model ∧
      ∀ e ∈ parity.isabelleEquations, e.holds (expand ⟨TypeModel.unit, N.sum Recursion.builtinModel⟩) :=
  ⟨_, (recursive_extension parity _ Data.model (parity.structural_total parity_checked Data.model)).mp rfl⟩

end Mutual

section Inductive

open Indreln Indreln.Examples

attribute [local instance] Peano.types

/-- The declared `Indreln2.nat` and the built-in natural have the same
Lean carrier in this model but have distinct target types. -/
theorem nominal_nat (X : List (Ty 0)) : ty X Peano.ty ≠ ty X .nat :=
  fun h => by cases h

/-- The generated body quantifies over predicates. Its table includes
the preceding addition block, never multiplication. -/
noncomputable def multiplication : Nat → Nat → Nat → ULift.{0} Bool :=
  value (encodeTable (Compile.model (Compile.extend add Peano.model))) (Compile.declaration mul 0)
    Fin.elim0

theorem multiplication_iff (a b c : Nat) :
    HOLLight.Carrier.Truth (multiplication a b c) ↔ a * b = c := by
  unfold multiplication
  rw [value_eq, decodeTable_encodeTable]
  exact (Compile.eval_declaration _ _ mul 0 (triple a b c)).trans (mul_iff a b c)

example : HOLLight.Carrier.Truth (multiplication 3 4 12) := (multiplication_iff ..).mpr rfl

example : ¬ HOLLight.Carrier.Truth (multiplication 3 4 7) := by rw [multiplication_iff]; decide

end Inductive

end Silmaril.Logic.Lem.ToIsabelle.Examples
