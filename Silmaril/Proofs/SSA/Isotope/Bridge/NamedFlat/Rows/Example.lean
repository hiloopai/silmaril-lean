module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Rows.Example.Defs
public import Silmaril.SSA.LambdaRTL.CFG.Cyclic.Captures.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.OneRequest.Defs

/-! # Proofs: the block-read tables -/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat.RowsExample

open Silmaril.SSA.LambdaRTL
open ObserveExample (N)

/-- The polling operation is visible (not pure). -/
theorem poll_visible : ∀ f : LambdaSSA.Acyclic.FlatLetCase.RunExample.PollOp,
    ¬ IsPure (false : Bool) f := fun f hf => by
  cases f
  exact absurd hf (by simp [IsPure, instrEff, HasEff.eff])

theorem readRA_elaborateCaptures : elaborateCaptures readRA [N 9] ![N 7] = some readA := by
  have h : ∃ g, elaborateCaptures readRA [N 9] ![N 7] = some g ∧ g.entry = readA.entry ∧
      ∀ j, g.block j = readA.block j :=
    ⟨_, rfl, rfl, fun j => by fin_cases j; rfl⟩
  obtain ⟨g, hg, he, hb⟩ := h
  rw [hg]
  congr 1
  cases g
  exact (LambdaSSA.FiniteCFG.mk.injEq _ _ _ _).mpr ⟨he, funext hb⟩

theorem readRB_elaborateCaptures : elaborateCaptures readRB [N 9] ![N 7] = some readB := by
  have h : ∃ g, elaborateCaptures readRB [N 9] ![N 7] = some g ∧ g.entry = readB.entry ∧
      ∀ j, g.block j = readB.block j :=
    ⟨_, rfl, rfl, fun j => by fin_cases j <;> rfl⟩
  obtain ⟨g, hg, he, hb⟩ := h
  rw [hg]
  congr 1
  cases g
  exact (LambdaSSA.FiniteCFG.mk.injEq _ _ _ _).mpr ⟨he, funext hb⟩

/-- The default elaborator rejects the table: its blocks cannot see `x`. -/
theorem readRA_elaborate_none : elaborate readRA [N 9] ![N 7] = none := rfl

theorem readRA_readOnly : CFG.Cyclic.Captures.ReadOnly (Finset.univ.image ![N 7]) readRA := by
  unfold CFG.Cyclic.Captures.ReadOnly
  decide

theorem readRB_readOnly : CFG.Cyclic.Captures.ReadOnly (Finset.univ.image ![N 7]) readRB := by
  unfold CFG.Cyclic.Captures.ReadOnly
  decide

end Silmaril.Isotope.Bridge.NamedFlat.RowsExample
