module

public import Silmaril.SSA.CASOutcomes.Defs

/-! Silmaril results on Neel Krishnaswami's *ssa-v2* (§§1.3 and 5.4
of concurrent/ra/cas.md). The statements concern individual machine steps. -/

public section
namespace SSA.CASOutcomes.Proofs

open Nom RAV
variable {A : Type} [DecidableEq A] [Infinite A] {l : A} {w w' b : Val A}
  {V U : RA.View A} {m m' : Mem A} {h : Hist A}

private theorem take_step {r : Val A ⊕ PUnit.{1}} {h' : Hist A}
    (e : m.val l = some ⟨h⟩) (seen : h.firstTs ≤ V.ts l)
    (update : ((r, U), h') ∈ Atomic.casUpd l w w' V h) :
    Step l w w' V m r U (m.insert l ⟨h'⟩) := by
  refine ⟨_, (Atomic.step_cas ..).trans (Atomic.acc_some e seen), ?_,
    Finset.empty_subset _, Finset.disjoint_empty_left _⟩
  exact ⟨(r, U), h', update, rfl⟩

theorem mismatch_iff (e : m.val l = some ⟨h⟩) :
    Step l w w' V m (.inl b) U m' ↔
      h.firstTs ≤ V.ts l ∧ b ≠ w ∧ m' = m ∧
        ∃ t P, h.Reads (V.ts l) t (b, P) ∧ U = V ⊔ P := by
  constructor
  · rintro ⟨_, hs, ho, hb, _⟩
    obtain ⟨seen, _, t, ⟨z, P⟩, hr, hd | hd⟩ := Atomic.cas_mem e hs ho hb
    · obtain ⟨hne, he, hv, hm⟩ := hd
      cases Sum.inl.inj he
      exact ⟨seen, hne, hm, t, P, hr, hv⟩
    · cases hd.2.2.1
  · rintro ⟨seen, hne, hm, t, P, hr, hv⟩
    subst m'
    subst U
    have hs := take_step (w' := w') e seen ⟨t, (b, P), hr, .inl ⟨hne, rfl⟩⟩
    rw [FMap.insert_eq_self e] at hs
    exact hs

theorem success_iff (e : m.val l = some ⟨h⟩) (hc : h.Chain) :
    Step l w w' V m (.inr .unit) U m' ↔
      h.firstTs ≤ V.ts l ∧ h.lastVal = w ∧ U = Atomic.casVw l V h.last h.lastTs ∧
        m' = m.insert l ⟨h.add (h.lastTs + 1) (Nat.succ_pos _) (w', U)⟩ := by
  constructor
  · rintro ⟨_, hs, ho, hb, _⟩
    have seen := (Atomic.cas_mem e hs ho hb).1
    rcases Atomic.cas_mem_chain hc e hs ho hb with ⟨_, _, _, _, he, _⟩ | ⟨hw, _, hu, hm⟩
    · cases he
    · exact ⟨seen, hw, hu, hm⟩
  · rintro ⟨seen, hw, hu, hm⟩
    subst U
    subst m'
    have free : h.msg (h.lastTs + 1) = none := by
      by_contra occupied
      exact Nat.not_succ_le_self _ (Hist.le_lastTs occupied)
    exact take_step e seen ⟨_, _, h.reads_last _, .inr ⟨hw, free, rfl⟩⟩

theorem stale_or_success (e : m.val l = some ⟨h⟩) (hc : h.Chain)
    (hv : V.ts l = h.lastTs) (hd : b ≠ w) :
    ∃ V₁ m₁ V₂ m₂ U V₃ m₃,
      Step l h.lastVal b V m (.inr .unit) V₁ m₁ ∧
      Step l b w V₁ m₁ (.inr .unit) V₂ m₂ ∧
      Step l w w' V m₂ (.inl b) U m₂ ∧ V.ts l < U.ts l ∧
      Step l w w' V m₂ (.inr .unit) V₃ m₃ := by
  let V₁ := Atomic.casVw l V h.last h.lastTs
  let h₁ := h.add (h.lastTs + 1) (Nat.succ_pos _) (b, V₁)
  let m₁ := m.insert l ⟨h₁⟩
  let V₂ := Atomic.casVw l V₁ h₁.last h₁.lastTs
  let h₂ := h₁.add (h₁.lastTs + 1) (Nat.succ_pos _) (w, V₂)
  let m₂ := m₁.insert l ⟨h₂⟩
  have seen : h.firstTs ≤ V.ts l := hv.symm ▸ h.firstTs_le_lastTs
  have more : V.ts l < V₁.ts l := by
    unfold V₁
    rw [Atomic.casVw_ts_self, hv]
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
  have h₁c := hc.add_succ (b, V₁)
  have h₂c := h₁c.add_succ (w, V₂)
  have e₁ : m₁.val l = some ⟨h₁⟩ := FMap.val_insert_self ..
  have e₂ : m₂.val l = some ⟨h₂⟩ := FMap.val_insert_self ..
  have s₁ : h₁.firstTs ≤ V.ts l :=
    (Hist.firstTs_add _ _ (Nat.lt_succ_self _)).le.trans seen
  have s₂ : h₂.firstTs ≤ V.ts l :=
    (Hist.firstTs_add _ _ (Nat.lt_succ_self _)).le.trans s₁
  have t₁ : h₁.lastTs = h.lastTs + 1 := Hist.lastTs_add _ _ (Nat.lt_succ_self _)
  have older : h₂.Reads (V.ts l) h₁.lastTs (b, V₁) := by
    refine ⟨?_, .inl (by rw [hv, t₁]; exact Nat.le_succ _)⟩
    unfold h₂
    rw [Hist.add_msg_ne _ _ _ (Nat.ne_of_lt (Nat.lt_succ_self _)), t₁]
    exact Hist.add_msg_self ..
  refine ⟨V₁, m₁, V₂, m₂, V ⊔ V₁, _, _, (success_iff e hc).2 ⟨seen, rfl, rfl, rfl⟩,
    (success_iff e₁ h₁c).2 ⟨s₁.trans more.le, Hist.lastVal_add _ _ _ (Nat.lt_succ_self _),
      rfl, rfl⟩, (mismatch_iff e₂).2 ⟨s₂, hd, rfl, _, _, older, rfl⟩, ?_,
    (success_iff e₂ h₂c).2 ⟨s₂, Hist.lastVal_add _ _ _ (Nat.lt_succ_self _), rfl, rfl⟩⟩
  rw [RA.View.sup_ts]
  exact more.trans_le (le_max_right _ _)

end SSA.CASOutcomes.Proofs
