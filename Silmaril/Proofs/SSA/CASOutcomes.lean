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

end SSA.CASOutcomes.Proofs
