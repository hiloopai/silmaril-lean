module

public import Silmaril.Cerberus.MemoryModel.RC11.Defs

/-! # Kernel proofs for the Cerberus RC11 scalar cases -/

@[expose] public section

namespace Silmaril.Cerberus.MemoryModel.RC11

open Silmaril.Cerberus
open Silmaril.Machine.MemoryModel.Axiomatic

private def rankNoThinAir : Fin 6 → Nat := fun i =>
  if i.val = 3 ∨ i.val = 5 then 1 else 0

private def rankCoherence : Fin 6 → Nat := fun i =>
  if i.val = 0 ∨ i.val = 1 then 0 else if i.val = 3 ∨ i.val = 5 then 1 else 2

private theorem sb_wellFormed : sbGraph.wellFormed sbWitness = true := by
  decide

private theorem sb_po_rank : ∀ a b, sbGraph.hbBase a b = true →
    rankNoThinAir a < rankNoThinAir b := by
  decide

private theorem sb_rf_rank : ∀ a b, sbGraph.rf a b = true →
    rankNoThinAir a < rankNoThinAir b := by
  decide

private theorem sb_fr_rank : ∀ a b, sbWitness.fr a b = true →
    rankCoherence a < rankCoherence b := by
  decide

private theorem sb_co_rank : ∀ a b, sbGraph.co a b = true →
    rankCoherence a < rankCoherence b := by
  decide

private theorem sb_sw_empty : sbGraph.sw = fun _ _ => false := by
  funext a b
  fin_cases a <;> fin_cases b <;> decide

private theorem sb_hb_path : ∀ {a b : Fin 6},
    Relation.TransGen (Rel.Holds sbGraph.hbBase) a b →
      (a.val = 2 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 5) := by
  intro a b hp
  induction hp with
  | single h =>
      change (Rel.union sbPo sbGraph.sw) _ _ = true at h
      rw [sb_sw_empty] at h
      simpa [Rel.union, sbPo] using h
  | tail hstep hnext ih =>
      rcases ih with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · change (Rel.union sbPo sbGraph.sw) _ _ = true at hnext
        rw [sb_sw_empty] at hnext
        simp [Rel.union, sbPo, hb] at hnext
      · change (Rel.union sbPo sbGraph.sw) _ _ = true at hnext
        rw [sb_sw_empty] at hnext
        simp [Rel.union, sbPo, hb] at hnext

private theorem sb_hb_loc_empty : ∀ a b, sbGraph.hbLoc a b → False := by
  intro a b ⟨hp, hloc⟩
  rcases sb_hb_path hp with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have ha' : a = ⟨2, by decide⟩ := Fin.ext ha
    have hb' : b = ⟨3, by decide⟩ := Fin.ext hb
    subst a; subst b
    norm_num [sbGraph, sbEvent] at hloc
  · have ha' : a = ⟨4, by decide⟩ := Fin.ext ha
    have hb' : b = ⟨5, by decide⟩ := Fin.ext hb
    subst a; subst b
    norm_num [sbGraph, sbEvent] at hloc

private theorem sb_hb_loc_rank : ∀ a b, sbGraph.hbLoc a b →
    rankCoherence a < rankCoherence b := by
  intro a b h
  exact False.elim (sb_hb_loc_empty a b h)

/-- The relaxed both-zero execution is admitted by the declared Cerberus RC11 fragment. -/
theorem sb_rc11 : sbRC11 := by
  exact Graph.rc11_of_rank sbGraph sbWitness rankNoThinAir rankCoherence
    sb_po_rank sb_rf_rank sb_fr_rank sb_co_rank sb_hb_loc_rank sb_wellFormed

private theorem sc_order_cycle (o : Graph.SCOrder sbGraph) : False := by
  have h23 : o.order ⟨2, by decide⟩ ⟨3, by decide⟩ = true :=
    o.po_le _ _ (by decide)
  have h45 : o.order ⟨4, by decide⟩ ⟨5, by decide⟩ = true :=
    o.po_le _ _ (by decide)
  have h02 : o.order ⟨0, by decide⟩ ⟨2, by decide⟩ = true :=
    o.co_le _ _ (by decide)
  have h14 : o.order ⟨1, by decide⟩ ⟨4, by decide⟩ = true :=
    o.co_le _ _ (by decide)
  rcases o.total ⟨2, by decide⟩ ⟨5, by decide⟩ (by decide) with h25 | h52
  · have h20 : o.order ⟨2, by decide⟩ ⟨0, by decide⟩ := by
      rcases o.latest ⟨0, by decide⟩ ⟨5, by decide⟩ (by decide) ⟨2, by decide⟩ (by decide) (by decide) h25 with h | h
      · exact h
      · cases h
    have hc := o.trans _ _ _ h02 h20
    have hf := o.irrefl (⟨0, by decide⟩ : Fin 6)
    rw [hc] at hf
    exact Bool.noConfusion hf
  · rcases o.total ⟨4, by decide⟩ ⟨3, by decide⟩ (by decide) with h43 | h34
    · have h41 : o.order ⟨4, by decide⟩ ⟨1, by decide⟩ := by
        rcases o.latest ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide) ⟨4, by decide⟩ (by decide) (by decide) h43 with h | h
        · exact h
        · cases h
      have hc := o.trans _ _ _ h14 h41
      have hf := o.irrefl (⟨1, by decide⟩ : Fin 6)
      rw [hc] at hf
      exact Bool.noConfusion hf
    · have h24 : o.order ⟨2, by decide⟩ ⟨4, by decide⟩ :=
        o.trans _ _ _ h23 h34
      have h25' : o.order ⟨2, by decide⟩ ⟨5, by decide⟩ :=
        o.trans _ _ _ h24 h45
      have hc := o.trans _ _ _ h25' h52
      have hf := o.irrefl (⟨2, by decide⟩ : Fin 6)
      rw [hc] at hf
      exact Bool.noConfusion hf

/-- The same both-zero witness is impossible under explicit sequential consistency. -/
theorem sb_not_sc : ¬ sbGraph.sc sbWitness := by
  rintro ⟨-, o, -⟩
  exact sc_order_cycle o

/-- The RC11 and SC verdicts are intentionally different for this witness. -/
theorem sb_verdict : sbRC11 ∧ ¬ sbGraph.sc sbWitness := ⟨sb_rc11, sb_not_sc⟩


private def readThenWriteOrder : BRel 3 := fun a b => decide (a.val < b.val)

private theorem readThenWriteOrder_acyclic :
    Rel.Acyclic (Rel.Holds readThenWriteOrder) := by
  apply Rel.acyclic_of_rank (fun i : Fin 3 => i.val)
  intro a b h
  simpa [readThenWriteOrder, Rel.Holds] using h

/-- A future same-location write is valid when the read takes the initialization value. -/
theorem sc_read_then_write : readThenWriteGraph.sc readThenWriteWitness := by
  refine ⟨by decide, ⟨readThenWriteOrder, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩, readThenWriteOrder_acyclic⟩

/-- An rf source after its read is rejected by the explicit SC order. -/
theorem backwards_rf_not_sc : ¬ backwardsRfGraph.sc backwardsRfWitness := by
  intro h
  rcases h with ⟨-, o, -⟩
  have hpo : o.order ⟨1, by decide⟩ ⟨2, by decide⟩ = true := o.po_le _ _ (by decide)
  have hrf : o.order ⟨2, by decide⟩ ⟨1, by decide⟩ = true := o.rf_before _ _ (by decide)
  have hc := o.trans _ _ _ hpo hrf
  have hi := o.irrefl (⟨1, by decide⟩ : Fin 3)
  rw [hc] at hi
  exact Bool.noConfusion hi

/-- A non-unique rf witness is rejected. -/
def duplicateRfGraph : Graph 4 where
  event
    | ⟨0, _⟩ => ⟨0, 0, .write, 0, 0, .relaxed, true⟩
    | ⟨1, _⟩ => ⟨0, 0, .write, 0, 0, .relaxed, false⟩
    | ⟨2, _⟩ => ⟨0, 0, .read, 0, 0, .relaxed, false⟩
    | ⟨3, _⟩ => ⟨0, 1, .write, 0, 1, .relaxed, false⟩
  po := fun a b => decide (a.val = 2 ∧ b.val = 3)
  rf := fun a b => decide ((a.val = 0 ∧ b.val = 2) ∨ (a.val = 1 ∧ b.val = 2))
  co := fun a b => decide ((a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 3) ∨ (a.val = 0 ∧ b.val = 3))

def duplicateRfWitness : Graph.Witness duplicateRfGraph :=
  ⟨fun a b => decide ((a.val = 2 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 3))⟩

theorem duplicate_rf_rejected : duplicateRfGraph.wellFormed duplicateRfWitness = false := by
  decide

/-- A wrong rf value is rejected. -/
def wrongValueGraph : Graph 2 where
  event
    | ⟨0, _⟩ => ⟨0, 0, .write, 0, 1, .relaxed, true⟩
    | ⟨1, _⟩ => ⟨0, 0, .read, 0, 0, .relaxed, false⟩
  po := fun _ _ => false
  rf := fun a b => decide (a.val = 0 ∧ b.val = 1)
  co := fun _ _ => false

def wrongValueWitness : Graph.Witness wrongValueGraph := ⟨fun _ _ => false⟩

theorem wrong_value_rf_rejected : wrongValueGraph.wellFormed wrongValueWitness = false := by
  decide

/-- A fr edge that is not derived from rf and co is rejected. -/
def wrongFrGraph : Graph 2 where
  event
    | ⟨0, _⟩ => ⟨0, 0, .write, 0, 0, .relaxed, true⟩
    | ⟨1, _⟩ => ⟨0, 0, .read, 0, 0, .relaxed, false⟩
  po := fun _ _ => false
  rf := fun a b => decide (a.val = 0 ∧ b.val = 1)
  co := fun _ _ => false

def wrongFrWitness : Graph.Witness wrongFrGraph := ⟨fun a b => decide (a.val = 1 ∧ b.val = 0)⟩

theorem wrong_fr_rejected : wrongFrGraph.wellFormed wrongFrWitness = false := by
  decide

end Silmaril.Cerberus.MemoryModel.RC11
