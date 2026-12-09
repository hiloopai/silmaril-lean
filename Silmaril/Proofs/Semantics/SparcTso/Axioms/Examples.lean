module

public import Silmaril.Semantics.SparcTso.Axioms.Defs
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fintype.EquivFin

/-!
# SPARC TSO axioms: the §2.2 example

The program order `(x:=2 → x=2) ∥ (x:=3 → x=3)` of Kavanagh–Brookes §2.2. Its
linearisation `x:=2 < x:=3 < x=3 < x=2` violates axiom Va, while the total order
`x=2 < x:=2 < x=3 < x:=3`, which does not extend the program order, is
TSO-consistent with it.
-/

@[expose] public section

namespace Silmaril.Proofs.Semantics.SparcTso.Axioms

open Silmaril.Semantics Silmaril.Semantics.SparcTso Silmaril.Semantics.SparcTso.Example22

theorem example22_programOrder : ProgramOrder Example22.pomset where
  po e := by fin_cases e <;> trivial
  finiteHeight _ := Subtype.finite (α := Fin 4)

theorem example22_tso (σ : Unit → Option ℕ) :
    TsoConsistent Example22.pomset (fun a b => rankTso a < rankTso b) σ where
  irrefl a := Nat.lt_irrefl _
  trans := Nat.lt_trans
  ordering := by unfold AxO; decide
  value := by
    intro r x v h
    cases x
    right; left
    fin_cases r <;> simp at h <;> subst h <;> unfold AxVb Pomset.le <;> decide
  loadOp := by unfold AxL; decide
  storeStore := by unfold AxS; decide
  fork := by unfold AxF Pomset.Incomparable Pomset.le; decide
  join := by unfold AxJ Pomset.Incomparable Pomset.le; decide

theorem example22_lin_not_tso (σ : Unit → Option ℕ) :
    ¬ TsoConsistent Example22.pomset (fun a b => rankLin a < rankLin b) σ := by
  intro h
  rcases h.value 1 () 2 rfl with h | h | h
  · revert h; unfold AxVa TLe Pomset.le; decide
  · revert h; unfold AxVb Pomset.le; decide
  · obtain ⟨h, -⟩ := h
    exact h 2 rfl (Or.inr (by decide))

theorem example22_lin_extends :
    ∀ a b, Example22.pomset.lt a b → rankLin a < rankLin b := by decide

theorem example22_tso_not_extends :
    ¬ ∀ a b, Example22.pomset.lt a b → rankTso a < rankTso b := by decide

end Silmaril.Proofs.Semantics.SparcTso.Axioms
