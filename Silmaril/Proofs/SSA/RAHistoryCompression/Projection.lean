module

public import Silmaril.Proofs.SSA.RAHistoryCompression.Update

public section

namespace SSA.RAF.Proofs

variable {A : Type} [DecidableEq A] {J K : Archive A} {U W : RA.View A}
  {e : Event A} {x : A} {v : Val A}

theorem success_excludes_fault (step : FullStep J U e K W) : ¬FullFault J U e := by
  cases step with
  | read hl hr =>
    obtain ⟨_, _, _, ha⟩ := hr
    rintro (hn | hr | ⟨t, he, ht⟩)
    · exact hn hl
    · exact Nat.not_lt_of_ge (ha _ (tip_ne hl)) hr
    · exact Nat.not_lt_of_ge (ha t he) ht
  | write hl hw | free hl hw =>
    rintro (hn | hr)
    · exact hn hl
    · exact Nat.not_lt_of_ge hw.2.1 hr
  | alloc => exact id

theorem read_fault_iff (hj : Justified J U) (hb : (J x).bounded) (v : Val A) :
    FullFault J U (.read x v) ↔ ¬∃ b K W, FullStep J U (.read x b) K W := by
  constructor
  · rintro fault ⟨_, _, _, st⟩
    exact success_excludes_fault st fault
  · intro hn
    by_cases hl : (J x).live
    · by_cases hr : U.ts x < (J x).na
      · exact .inr (.inl hr)
      · have he : U.ts x = (J x).na := le_antisymm (view_bound hj hb) (le_of_not_gt hr)
        obtain ⟨b, W, hv⟩ := hl
        exact (hn ⟨b, _, _, .read ⟨b, W, hv⟩ ⟨_, hv, he.le, fun s hs => (hb s hs).trans he.ge⟩⟩).elim
    · exact .inl hl

theorem write_fault_iff (hb : (J x).bounded) (v : Val A) :
    FullFault J U (.write x v) ↔ ¬∃ K W, FullStep J U (.write x v) K W := by
  constructor
  · rintro fault ⟨_, _, st⟩
    exact success_excludes_fault st fault
  · intro hn
    by_cases hl : (J x).live
    · by_cases hr : U.ts x < (J x).na
      · exact .inr hr
      · have hw : (J x).writes (U.ts x) (U.ts x + 1) :=
          (writes_iff hb (tip_ne hl)).mpr ⟨by omega, by omega⟩
        exact (hn ⟨_, _, .write hl hw⟩).elim
    · exact .inl hl

theorem free_fault_iff (hb : (J x).bounded) :
    FullFault J U (.free x) ↔ ¬∃ K W, FullStep J U (.free x) K W := by
  constructor
  · rintro fault ⟨_, _, st⟩
    exact success_excludes_fault st fault
  · intro hn
    by_cases hl : (J x).live
    · by_cases hr : U.ts x < (J x).na
      · exact .inr hr
      · have hw : (J x).writes (U.ts x) (U.ts x + 1) :=
          (writes_iff hb (tip_ne hl)).mpr ⟨by omega, by omega⟩
        exact (hn ⟨_, _, .free hl hw⟩).elim
    · exact .inl hl

theorem free_advances (hj : Justified J U) (hb : (J x).bounded)
    (step : FullStep J U (.free x) K W) : (K x).dead ∧ U.ts x < W.ts x := by
  cases step with
  | @free _ t hl hw =>
    exact ⟨⟨U.set x t, by simp [Log.tip]⟩,
      by rw [RA.View.set_ts_self]; exact (view_bound hj hb).trans_lt (hw.2.2 _ (tip_ne hl))⟩

theorem alloc_stamp (s : FullStep J U (.alloc x v) K W) : 2 ≤ W.ts x := by
  cases s with
  | alloc hx ha ht =>
    obtain ⟨_, _⟩ := (alloc_times hx).mp ⟨ha, ht⟩
    rw [RA.View.set_ts_self]
    omega

variable [Infinite A] {D : Finset A} {m : RAV.Mem A} {c : RAV.Hist A}

theorem absent_iff (h : Related D J m) (x : A) :
    m.val x = none ↔ J x = .empty ∨ (J x).dead := by
  cases h.cell x with
  | vacant he hm => exact ⟨fun _ => .inl he, fun _ => hm⟩
  | retired hd hm => exact ⟨fun _ => .inr hd, fun _ => hm⟩
  | current _ _ he _ hm =>
    have hl : (J x).live := ⟨_, _, he⟩
    constructor
    · intro hz; cases hm.symm.trans hz
    · rintro (hz | hd)
      · exact ((tip_ne hl) (by rw [hz]; rfl)).elim
      · exact (not_dead hl hd).elim

theorem live_suffix (h : Related D J m) (he : m.val x = some ⟨c⟩) :
    ∃ W, Views J W c.lastVw ∧ (J x).na = stamp c.lastTs ∧
      (∀ s, c.msg s ≠ none ↔ s = c.lastTs) ∧
      ∀ u, (J x).na ≤ u → (J x).msgs.msg u =
        if u = stamp c.lastTs then some (.data c.lastVal, W) else none := by
  have hl := live_of_cell h (he ▸ Option.some_ne_none _)
  obtain ⟨t, ht, v, W, Z, hn, hv, hz, hm⟩ := current h hl
  have hc : c = .one t ht (v, Z) := congrArg Excl.val (Option.some.inj (he.symm.trans hm))
  subst c
  simp only [RAV.Hist.lastVw_one, RAV.Hist.lastTs_one, RAV.Hist.lastVal_one, stamp,
    ite_eq_right (Nat.ne_of_gt ht)]
  refine ⟨W, hz, hn, ?_, ?_⟩
  · intro s
    exact ⟨RAV.Hist.one_msg_ne ht (v, Z), fun e => by simp [e]⟩
  · intro u hu
    rw [← hn]
    by_cases e : u = (J x).na
    · simpa [e, Log.tip] using hv
    · rw [ite_eq_right e]
      by_contra hh
      exact e (le_antisymm (h.bound x u hh) hu)

end SSA.RAF.Proofs
