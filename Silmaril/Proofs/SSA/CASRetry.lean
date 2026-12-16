module

public import Silmaril.SSA.CASRetry.Defs

/-! Machine steps of the counter in Neel Krishnaswami's *ssa-v2*,
concurrent/ra/cas.md §7.3. A mismatch sets the expected value for
the retry. These results require no assumption about scheduling. -/

public section
namespace SSA.CASRetry.Proofs

open Nom RAV CASOutcomes
variable {A : Type} {l : A} {h : Hist A}
  {a b w : Val A} {P V U : RA.View A} {t : ℕ}

theorem later {n u : ℕ} (hm : h.msg t = some (a, P)) (ht : t ≤ n)
    (hr : h.Reads n u (b, U)) (hne : b ≠ a) : t < u := by
  have hle : t ≤ u := hr.2.elim ht.trans fun e =>
    e.symm ▸ Hist.le_lastTs (hm.trans_ne (Option.some_ne_none _))
  refine lt_of_le_of_ne hle ?_
  rintro rfl
  exact hne (congrArg Prod.fst (Option.some.inj (hr.1.symm.trans hm)))

variable [DecidableEq A]

theorem one (ht : 0 < t) (hv : t ≤ V.ts l) :
    Publishes l (Hist.one t ht (a, V)) := by
  intro u b W hu
  have eq := Hist.one_msg_ne ht (a, V) (hu.trans_ne (Option.some_ne_none _))
  subst u
  rw [Hist.one_msg_self] at hu
  have hw : V = W := congrArg Prod.snd (Option.some.inj hu)
  exact hw ▸ hv

theorem append (hh : Publishes l h) :
    Publishes l (h.add (h.lastTs + 1) (Nat.succ_pos _)
      (w, Atomic.casVw l V h.last h.lastTs)) := by
  intro u b W hu
  by_cases e : u = h.lastTs + 1
  · subst u
    rw [Hist.add_msg_self] at hu
    have eq : Atomic.casVw l V h.last h.lastTs = W := congrArg Prod.snd (Option.some.inj hu)
    rw [← eq, Atomic.casVw_ts_self]
    exact le_max_right _ _
  · rw [Hist.add_msg_ne h _ _ e] at hu
    exact hh _ _ _ hu

variable [Infinite A] {m m' : Mem A}

theorem acquire (e : m.val l = some ⟨h⟩) (hh : Publishes l h)
    (hs : Step l a w V m (.inl b) U m') :
    m' = m ∧ ∃ u W, h.Reads (V.ts l) u (b, W) ∧ u ≤ U.ts l := by
  obtain ⟨_, _, he, u, W, hr, rfl⟩ := (mismatch_iff e).mp hs
  refine ⟨he, u, W, hr, ?_⟩
  rw [RA.View.sup_ts]
  exact (hh _ _ _ hr.1).trans (le_max_right _ _)

theorem retry (e : m.val l = some ⟨h⟩) (hh : Publishes l h)
    (hm : h.msg t = some (a, P)) (ht : t ≤ V.ts l)
    (hs : Step l a w V m (.inl b) U m') :
    m' = m ∧ ∃ u W, h.Reads (V.ts l) u (b, W) ∧ t < u ∧ u ≤ U.ts l := by
  obtain ⟨he, u, W, hr, hu⟩ := acquire e hh hs
  exact ⟨he, u, W, hr, later hm ht hr ((mismatch_iff e).mp hs).2.1, hu⟩

theorem last_iff {reply : Val A ⊕ PUnit.{1}} (e : m.val l = some ⟨h⟩)
    (hc : h.Chain) (hv : h.lastTs ≤ V.ts l) :
    Step l h.lastVal w V m reply U m' ↔
      reply = .inr .unit ∧ U = Atomic.casVw l V h.last h.lastTs ∧
        m' = m.insert l ⟨h.add (h.lastTs + 1) (Nat.succ_pos _) (w, U)⟩ := by
  constructor
  · intro hs
    cases reply with
    | inl b =>
      obtain ⟨_, hne, _, _, _, hr, _⟩ := (mismatch_iff e).mp hs
      exact (hne (congrArg Prod.fst (hr.eq_last hv).2)).elim
    | inr r =>
      cases r
      exact ⟨rfl, ((success_iff e hc).mp hs).2.2⟩
  · rintro ⟨rfl, hu, hm⟩
    exact (success_iff e hc).mpr ⟨h.firstTs_le_lastTs.trans hv, rfl, hu, hm⟩

end SSA.CASRetry.Proofs
