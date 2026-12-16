module

public import Silmaril.Dwarf.Info.Tree

public section
namespace Silmaril.Proofs.Dwarf.Info

open Silmaril.Dwarf.Info

variable {p : Profile} {h : Header} {pos : Nat} {ps : List Nat} {es : List Event}

theorem checkForest_sound (ok : checkForest p h pos ps es) : Forest p h pos ps es := by
  induction es generalizing pos ps with
  | nil =>
    cases ps <;> simp [checkForest] at ok
    subst pos
    exact .done
  | cons e rest ih =>
    cases ps with
    | nil => simp [checkForest] at ok
    | cons top ps =>
      cases e with
      | close start stop =>
        simp only [checkForest, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
        obtain ⟨⟨rfl, lt⟩, tail⟩ := ok
        exact .close lt (ih tail)
      | entry d =>
        simp only [checkForest, Bool.and_eq_true, decide_eq_true_eq] at ok
        exact .entry ok.1.1 ok.1.2 (ih ok.2)

theorem checkForest_complete (wf : Forest p h pos ps es) : checkForest p h pos ps es := by
  induction wf with
  | done => simp [checkForest]
  | close lt _ ih => simp [checkForest, lt, ih]
  | entry fits nested _ ih =>
    simp only [checkForest, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨fits, nested⟩, ih⟩

theorem check_iff (u : DebugUnit) : u.check p ↔ u.WellFormed p := by
  unfold DebugUnit.check DebugUnit.WellFormed
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    ⟨checkForest_sound, checkForest_complete⟩

theorem spans (wf : Forest p h pos ps es) :
    (∀ d ∈ es.filterMap Event.die?, pos ≤ d.pos ∧ d.pos < d.stop ∧ d.stop ≤ h.stop) ∧
    (es.filterMap Event.die?).Pairwise (fun a b => a.stop ≤ b.pos) := by
  induction wf with
  | done => simp
  | close progress _ ih =>
    refine ⟨?_, ih.2⟩
    intro d mem
    obtain ⟨lo, hi⟩ := ih.1 d mem
    exact ⟨Nat.le_trans (Nat.le_of_lt progress) lo, hi⟩
  | entry fits _ _ ih =>
    simp only [List.filterMap_cons, Event.die?, List.mem_cons, List.pairwise_cons]
    refine ⟨?_, fun d mem => (ih.1 d mem).1, ih.2⟩
    obtain ⟨eq, lt, hi, _⟩ := fits
    intro d mem
    rcases mem with rfl | tail
    · exact ⟨Nat.le_of_eq eq.symm, lt, hi⟩
    · obtain ⟨lo, rest⟩ := ih.1 d tail
      exact ⟨by omega, rest⟩

theorem entries_spans {u : DebugUnit} (wf : u.WellFormed p) :
    (∀ d ∈ u.entries, u.header.first ≤ d.pos ∧ d.pos < d.stop ∧ d.stop ≤ u.header.stop) ∧
    u.entries.Pairwise (fun a b => a.stop ≤ b.pos) := by
  obtain ⟨_, ⟨eq, lt, hi, _⟩, forest⟩ := wf
  obtain ⟨bounds, order⟩ := spans forest
  simp only [DebugUnit.entries, List.mem_cons, List.pairwise_cons]
  refine ⟨?_, fun d mem => (bounds d mem).1, order⟩
  intro d mem
  rcases mem with rfl | tail
  · exact ⟨Nat.le_of_eq eq.symm, lt, hi⟩
  · obtain ⟨lo, rest⟩ := bounds d tail
    exact ⟨by omega, rest⟩

end Silmaril.Proofs.Dwarf.Info
