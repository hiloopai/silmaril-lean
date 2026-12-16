module

public import Silmaril.SSA.FairPools.Spin.Defs

/-! Recovering the Stage 8 dynamics when the choice labels are forgotten. -/

public section

namespace SSA.FairPools.Spin.Proofs
open Nom RAModelBridge RAModelBridge.Spin
noncomputable section
variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {root : A} {c d : State A X} {i : Thr A} {B : Finset A}

theorem advance : RAModelBridge.Spin.Advance root c B d ↔ ∃ i, Takes root c i B d := by
  constructor
  · rintro ⟨s, m, ws, h, hd, rfl⟩
    suffices ∃ i, By i h by
      obtain ⟨i, hi⟩ := this
      exact ⟨i, s, m, ws, h, hi, hd, rfl⟩
    cases h with
    | base ht ha hf => exact ⟨_, .base ht ha hf⟩
    | fork ht ha hf => exact ⟨_, .fork ht ha hf⟩
    | join ht ha => exact ⟨_, .join ht ha⟩
    | detach ht ha => exact ⟨_, .detach ht ha⟩
    | newlock ht ha hf => exact ⟨_, .newlock ht ha hf⟩
    | acquire ht ha hf => exact ⟨_, .acquire ht ha hf⟩
    | release ht ha hf => exact ⟨_, .release ht ha hf⟩
    | destroy ht ha hf => exact ⟨_, .destroy ht ha hf⟩
  · rintro ⟨i, s, m, ws, h, _, hd, he⟩
    exact ⟨s, m, ws, h, hd, he⟩

theorem retry : Retry root c ↔ ∃ i ℓ r, Miss c i ℓ r := by
  constructor
  · rintro ⟨i, ℓ, κ, w, V, ht, hw, hp⟩
    obtain ⟨_, r, U, hm, _⟩ := probe_false_iff.mp hp
    exact ⟨i, ℓ, r, κ, w, U, ht, hw, hm⟩
  · rintro ⟨i, ℓ, r, κ, w, V, ht, hw, hm⟩
    exact ⟨i, ℓ, κ, w, _, ht, hw, probe_false_iff.mpr ⟨rfl, r, V, hm, rfl⟩⟩

theorem step : RAModelBridge.Spin.Step root c B d ↔ ∃ i v, Tick root c i B d v := by
  constructor
  · rintro (ha | ⟨rfl, rfl, hm⟩)
    · obtain ⟨i, ht⟩ := advance.mp ha
      exact ⟨i, none, ht⟩
    · obtain ⟨i, ℓ, r, h⟩ := retry.mp hm
      exact ⟨i, some (ℓ,r), rfl, rfl, h⟩
  · rintro ⟨i, _ | ⟨ℓ,r⟩, h⟩
    · exact .inl (advance.mpr ⟨i, h⟩)
    · exact .inr ⟨h.1, h.2.1, retry.mpr ⟨i, ℓ, r, h.2.2⟩⟩

theorem has_tree (h : Eligible root c i) : ∃ t, c.pool.tree i = some t := by
  rcases h with ⟨_, _, _, _, _, _, h, _⟩ | ⟨_, _, _, _, _, ht, _⟩
  · cases h <;> exact ⟨_, by assumption⟩
  · exact ⟨_, ht⟩

/-- The same thread cannot advance from a held acquire. -/
theorem takes_free {ℓ : A} {κ w} (ht : c.pool.tree i = some (Tree.node ⟨.inr .acquire, ℓ⟩ κ))
    (hw : c.words.val ℓ = some w) (ha : Takes root c i B d) : w.state = .free := by
  obtain ⟨s, m, ws, h, hi, _⟩ := ha
  cases hi with
  | base hn _ _ | fork hn _ _ | join hn _ | detach hn _ | newlock hn _ _ | release hn _ _ | destroy hn _ _ =>
    cases (ActSig.Act.mk.inj (Tree.node_act_inj (Option.some.inj (ht.symm.trans hn)))).1
  | acquire hn hw' hp =>
    obtain rfl := eq_of_heq (ActSig.Act.mk.inj (Tree.node_act_inj (Option.some.inj (ht.symm.trans hn)))).2
    obtain rfl := Option.some.inj (hw.symm.trans hw')
    exact (probe_true_iff.mp hp).1

omit [Infinite A] in
/-- Timestamp gaps after releases do not invalidate the upper bound. -/
private theorem bounded (p : Past A) {n : ℕ} (h : p.log.msg n ≠ none) : n < p.tick := by
  induction p with
  | empty => exact (h rfl).elim
  | free p _ ih | held p _ _ ih =>
    simp only [Past.tick]
    by_cases he : n = p.tick
    · omega
    rw [Past.log, RA.Hist.add_msg_ne _ _ he] at h
    have := ih h
    omega

theorem stale {ℓ : A} {r : ℕ} {w} (hm : Miss c i ℓ r)
    (hw : c.words.val ℓ = some w) (hf : w.state = .free) : r < w.past.tick := by
  obtain ⟨_, _, V, _, hw', h⟩ := hm
  obtain rfl := Option.some.inj (hw.symm.trans hw')
  have he : r ≠ w.past.tick := by
    rintro rfl
    cases hW : w.winner <;> simp [Word.hist, Word.state, hW] at hf h
  rw [Word.hist, RA.Hist.add_msg_ne _ _ he] at h
  exact bounded _ (by rw [h]; exact Option.some_ne_none _)

theorem propagates {p : Trace root X} (h : p.latest) : p.propagates := by
  rintro i ℓ b ⟨t, ht⟩
  refine ⟨t, fun k r hk _ he => ?_⟩
  obtain ⟨w, hw, hb⟩ := ht k hk
  rwa [h k ℓ r w he hw]

end
end SSA.FairPools.Spin.Proofs
