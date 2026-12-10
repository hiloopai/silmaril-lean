module

import Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Initialized.Symbolic.Realization.Thms

namespace Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Initialized.Symbolic.Tests

open Core Core.Dynamics Initialized.Operational Initialized.Operational.Installed
open PreexecSmt.FiniteValuations Silmaril.Logic.Smt

private def neg : Signed := ⟨-3, by unfold Mem.Concrete.IntRange; decide⟩

example (b : Bool) : ∃ q, compile (profile neg) b = some q ∧ q.wellFormed = true ∧
    q.wellSorted = true ∧ q.Sat :=
  ⟨_, emits _ _, wellFormed _ _, wellSorted _ _, sat _ _⟩

-- Even with an arbitrary assignment, the decoded integer is the actual
-- load result and the guarded edge is present on vertices 0 and 1.
example (ρ : Model) (hs : (query (profile neg) true).Holds ρ) :
    ρ readName = .int (-3) ∧ observed ρ = some (-3) ∧
    (∃ hr : @WitnessSmt.InRange 2 ρ, let w := WitnessSmt.decode ρ hr
      let x := ((profile neg).metadata (raw ρ)).fixed (Selected.decodeTags 1 ρ)
      w.rf 1 = 0 ∧ ((x.witness w).rf.guard x.active) (0 : Fin 2) (1 : Fin 2) = true) ∧
    ∃ s ls m, linked neg true ρ s ls m ∧
      Step (file neg true) ls (readyLoad (profile neg) m (stack neg true)) (.memory "Load")
        (resultAt (profile neg) true (-3) m (stack neg true)) := by
  obtain ⟨s, ls, _, m, h⟩ := realize neg true (emits _ _) hs
  obtain ⟨hr, out, edge⟩ := h.agreement.decoded
  have eq : raw ρ = -3 := (out.selected rfl).2
  refine ⟨h.agreement.cell.trans (congrArg _ eq), h.agreement.projection,
    ⟨hr, (out.selected rfl).1, (edge 0 1).mpr ⟨rfl, rfl, rfl⟩⟩, s, ls, m, h.path, ?_⟩
  rw [← eq]
  exact (h.agreement.load rfl).2

example : ¬ ∃ ρ, (query (profile neg) true).Holds ρ ∧ ρ readName = .int 4 :=
  fun h => (by decide : (4 : Int) ≠ -3) ((sat_value_iff _ true 4).mp h rfl)

-- False still fixes the guard and requires an integer, even off path.
example (ρ : Model) (hs : (query (profile neg) false).Holds ρ) :
    ρ (Selected.tagName 0) ≠ .bool true ∧ ρ readName ≠ .bool false := by
  obtain ⟨_, hz, hm⟩ := (holds_iff _ _ ρ).mp hs
  rw [hm.2, hz]
  constructor <;> intro h <;> cases h

-- Any raw integer, including one beyond signed range, is compatible with
-- the same empty active projection and literal unspecified result.
private def inactive (z : Int) : Prop :=
  ∃ ρ, (query (profile neg) false).Holds ρ ∧ ρ readName = .int z ∧ observed ρ = none ∧
    (∃ hr : @WitnessSmt.InRange 2 ρ, let w := WitnessSmt.decode ρ hr
      let x := ((profile neg).metadata (raw ρ)).fixed (Selected.decodeTags 1 ρ)
      ∀ i j, ((x.witness w).rf.guard x.active) i j ≠ true) ∧
    ∃ s ls m, linked neg false ρ s ls m ∧
      MemoryTrace.Run (file neg false) ls s ["Create", "Store", "Create", "Store"]
        ⟨.halt (.defined (.loaded (.unspecified intTy))), [], m⟩

private theorem offPath (z : Int) : inactive z := by
  obtain ⟨ρ, hs, hz⟩ := (sat_value_iff (profile neg) false z).mpr (by simp)
  obtain ⟨s, ls, _, m, h⟩ := realize neg false (emits _ _) hs
  obtain ⟨hr, _, edge⟩ := h.agreement.decoded
  exact ⟨ρ, hs, hz, h.agreement.projection,
    ⟨hr, fun i j he => Bool.false_ne_true ((edge i j).mp he).1⟩, s, ls, m, h.path, h.completion.run⟩

example : inactive 4 ∧ inactive 2147483648 := ⟨offPath _, offPath _⟩

end Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Initialized.Symbolic.Tests
