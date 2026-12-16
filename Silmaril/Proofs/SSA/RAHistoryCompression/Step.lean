module

public import Silmaril.Proofs.SSA.RAHistoryCompression.Update

public section

namespace SSA.RAF.Proofs

open Nom
variable {A : Type} [DecidableEq A] [Infinite A]
  {D : Finset A} {J K : Archive A} {m n : RAV.Mem A} {U V W Z : RA.View A}
  {e : Event A}

/-- Expand a compact action. Choose 1 for the hidden allocation marker. -/
theorem expand (h : Related D J m) (k : Views J U V) (ok : e.allowed D)
    (step : CompactStep m V e n Z) :
    ∃ K W, FullStep J U e K W ∧ Extends J K ∧ Related (e.reserve D) K n ∧ Views K W Z := by
  cases e with
  | read x v =>
    obtain ⟨O, hs, hr⟩ := step
    have hl := live_of_cell (x := x) h (fun hz => by rw [RAV.step_read_none hz] at hs; cases hs)
    obtain ⟨t, ht, b, P, Q, hn, he, hp, hm⟩ := current h hl
    obtain ⟨hv, _, hvb, hz, rfl⟩ := RAV.read_mem hm hs hr (Finset.empty_subset _)
    simp only [RAV.Hist.lastTs_one, RAV.Hist.lastVal_one, RAV.Hist.lastVw_one] at hv hvb hz
    subst v; subst Z
    have seen := (live_clock k (h.bound x) hl ht hn).2.mpr hv
    have hu := view_bound k.justified (h.bound x)
    have read := (reads_iff (h.bound x) (tip_ne hl)).mpr ⟨le_antisymm hu seen, he⟩
    exact ⟨_, _, .read hl read, extends_refl _, h, views_join k hp⟩
  | write x v =>
    obtain ⟨O, hs, hr⟩ := step
    have hl := live_of_cell (x := x) h (fun hz => by rw [RAV.step_write_none hz] at hs; cases hs)
    obtain ⟨t, ht, _, _, _, hn, _, _, hm⟩ := current h hl
    obtain ⟨hv, _, s, hp, _, hts, rfl, rfl⟩ := RAV.write_mem hm hs hr (Finset.empty_subset _)
    simp only [RAV.Hist.firstTs_one, RAV.Hist.lastTs_one] at hv hts
    have seen := (live_clock k (h.bound x) hl ht hn).2.mpr hv
    have hw : (J x).writes (U.ts x) (s + 1) :=
      (writes_iff (h.bound x) (tip_ne hl)).mpr ⟨seen, by omega⟩
    exact ⟨_, _, .write hl hw, push_grows hw (not_dead hl), write_related h k hl hp hw⟩
  | free x =>
    obtain ⟨O, hs, hr⟩ := step
    have hl := live_of_cell (x := x) h (fun hz => by rw [RAV.step_free_none hz] at hs; cases hs)
    obtain ⟨t, ht, _, _, _, hn, _, _, hm⟩ := current h hl
    obtain ⟨hv, _, rfl, rfl⟩ := RAV.free_mem hm hs hr (Finset.empty_subset _)
    rw [RAV.Hist.firstTs_one] at hv
    have seen := (live_clock k (h.bound x) hl ht hn).2.mpr hv
    have hw : (J x).writes (U.ts x) (t + 2) :=
      (writes_iff (h.bound x) (tip_ne hl)).mpr ⟨seen, by omega⟩
    exact ⟨_, _, .free hl hw, push_grows hw (not_dead hl), free_related h k hl hw⟩
  | alloc x v =>
    obtain ⟨O, hs, hr⟩ := step
    have hsub : {x} ⊆ supp (𝔸 := A) ((x, Z), n) := by simp [supp_prod, supp_name]
    obtain ⟨_, _, _, _, t, ht, rfl, rfl⟩ := RAV.alloc_mem hs hr hsub
    have he := h.unused x ok.1
    have hs' : 1 < t + 1 := by omega
    obtain ⟨hw, hw'⟩ := (alloc_times (U := U) he).mpr ⟨Nat.one_pos, hs'⟩
    exact ⟨_, _, .alloc he hw hw', init_grows he Nat.one_pos hs',
      alloc_related h k he ht Nat.one_pos hs'⟩

/-- Compress any allowed reference action, independently of the hidden marker times. -/
theorem compress (h : Related D J m) (k : Views J U V) (ok : e.allowed D)
    (step : FullStep J U e K W) :
    ∃ n Z, CompactStep m V e n Z ∧ Extends J K ∧ Related (e.reserve D) K n ∧ Views K W Z := by
  cases step with
  | @read x v P hl hr =>
    obtain ⟨t, ht, b, P', Q, hn, he, hp, hm⟩ := current h hl
    obtain ⟨hs, he'⟩ := (reads_iff (h.bound x) (tip_ne hl)).mp hr
    cases he.symm.trans he'
    have seen := (live_clock k (h.bound x) hl ht hn).2.mp hs.ge
    refine ⟨m, V ⊔ Q, ?_, extends_refl _, h, views_join k hp⟩
    exact ⟨_, RAV.step_read hm (by simpa using seen), by simp; rfl⟩
  | @write x v r hl hw =>
    obtain ⟨t, ht, _, _, _, hn, _, _, hm⟩ := current h hl
    obtain ⟨hs, hlt⟩ := (writes_iff (h.bound x) (tip_ne hl)).mp hw
    obtain ⟨hb, hv⟩ := live_clock k (h.bound x) hl ht hn
    cases r with
    | zero => omega
    | succ s =>
      have hp : 0 < s := by omega
      refine ⟨_, _, ?_, push_grows hw (not_dead hl), write_related h k hl hp hw⟩
      refine ⟨_, RAV.step_write hm (by simpa using hv.mp hs), s, hp, by omega, ?_, rfl⟩
      rw [RAV.Hist.lastTs_one]; omega
  | @free x t hl hw =>
    obtain ⟨s, hs, _, _, _, hn, _, _, hm⟩ := current h hl
    have seen := (live_clock k (h.bound x) hl hs hn).2.mp hw.2.1
    refine ⟨_, _, ?_, push_grows hw (not_dead hl), free_related h k hl hw⟩
    exact ⟨_, RAV.step_free hm (by simpa using seen), rfl⟩
  | @alloc x a r v he hw hw' =>
    obtain ⟨ha, har⟩ := (alloc_times he).mp ⟨hw, hw'⟩
    cases r with
    | zero => omega
    | succ t =>
      have ht : 0 < t := by omega
      refine ⟨_, _, ?_, init_grows he ha har, alloc_related h k he ht ha har⟩
      exact ⟨_, RAV.step_alloc v V m, x, t, ht, fun hz => ok.1 (h.names hz), ok.2,
        fun hz => ok.1 (view_names h k hz), rfl⟩

end SSA.RAF.Proofs
