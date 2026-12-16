module

public import Silmaril.Proofs.SSA.Refinement.Uniform.Observer

/-!
# No infinitely marked run can use only ranks

Adapts the Silmaril `LocalPoolUniformity` argument to the designated machine.

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Refinement.Uniform

open Nom Pool SepAlg
open PoolTraces.Uniformity (Rank Ledger Credit permits extendsMap)
open scoped Pointwise ProdAlg PoolTraces.Uniformity

namespace Proofs

private def Recorded (z : Share) (i : ℕ) (r : Rank) : Prop :=
  ∃ k, z.1.val.1.val k = some ⟨(i, .inl r)⟩

private structure Track (s : RunState) (z : Share) (i : ℕ) : Prop where
  live : Live false s.2.1 0 i
  fit : FitsAt sem s.2.1 (observer.part s.2.2) z
  full : ∀ j < i, ∃ r, Recorded z j r

variable {s u : RunState} {z z' : Share} {i j : ℕ}

private theorem Track.atMost (h : Track s z i) : s.2.2 ≤ i :=
  le_trans (fitCheck h.fit) (by
    change z.1.val.2.2.n ≤ i
    have e := liveIndex h.live h.fit
    have := z.1.property.1
    omega)

private theorem Track.lower (h : Track s z i) {r r' : Rank} (hj : j + 1 < s.2.2)
    (ha : Recorded z j r) (hb : Recorded z (j + 1) r') : r'.child r := by
  obtain ⟨a, ha⟩ := ha
  obtain ⟨b, hb⟩ := hb
  exact z.1.property.2 _ _ _ _ _ (lt_of_lt_of_le hj (fitCheck h.fit)) ha hb

private def Preserves (z z' : Share) : Prop := ∀ j r, Recorded z j r → Recorded z' j r

private theorem Preserves.trans {z''} (h : Preserves z z') (h' : Preserves z' z'') :
    Preserves z z'' := fun j r h₀ => h' j r (h j r h₀)

private theorem Track.step (h : Track s z i) (hs : (watch).step s u) :
    ∃ z' i', Track u z' i' ∧ Preserves z z' ∧ s.2.2 ≤ u.2.2 := by
  obtain ⟨_, z', hl, hf, he, hd⟩ := h.live.step h.fit hs
  rcases hd with ⟨rfl, hw⟩ | ⟨rfl, k, l, v, hv, _, hi⟩
  · have hpr : Preserves z z' := by simp only [Preserves, Recorded, hw, imp_self, implies_true]
    exact ⟨_, _, ⟨hl, hf, fun j hj => (h.full j hj).imp fun r hr => hpr j r hr⟩, hpr, he.ge⟩
  cases v with
  | inr _ => cases hv
  | inl r =>
    have hpr : Preserves z z' := by
      rintro j r ⟨a, ha⟩
      exact ⟨a, extendsMap (join_comm hi).1 ha⟩
    refine ⟨_, _, ⟨hl, hf, fun j hj => ?_⟩, hpr, he.ge⟩
    by_cases hji : j = i
    · subst j
      exact ⟨r, l, ticketIn hi⟩
    · exact (h.full j (by omega)).imp fun r hr => hpr j r hr

private theorem Track.move (h : Track s z i) {a} (hm : (watch).move s a u) :
    ∃ z', Track u z' i ∧ Preserves z z' ∧ u.2.2 = s.2.2 + 1 := by
  cases hm with
  | mk _ he hM hF _ =>
    obtain ⟨_, _, rfl, _, hj⟩ := he
    obtain rfl := hM.quiet_inv.1
    obtain ⟨z', hf⟩ := hF
    have hpr : Preserves z z' := by
      simp only [Preserves, Recorded, sameLedger h.fit hf, imp_self, implies_true]
    exact ⟨_, ⟨h.live, hf, fun j hj => (h.full j hj).imp fun r hr => hpr j r hr⟩, hpr, hj⟩

private theorem Track.reach (h : Track s z i) (hr : (watch).Reach s u) :
    ∃ z' i', Track u z' i' ∧ Preserves z z' ∧ s.2.2 ≤ u.2.2 := by
  induction hr with
  | refl => exact ⟨_, _, h, fun _ _ => id, le_rfl⟩
  | tail _ hs ih =>
    obtain ⟨_, _, h, hp, hle⟩ := ih
    rcases hs with hs | ⟨_, hm⟩
    · obtain ⟨_, _, h', hp', hle'⟩ := h.step hs
      exact ⟨_, _, h', hp.trans hp', hle.trans hle'⟩
    · obtain ⟨_, h', hp', hj⟩ := h.move hm
      exact ⟨_, _, h', hp.trans hp', hj.symm ▸ hle.trans (Nat.le_succ _)⟩

private theorem Track.advance (h : Track s z i) (hi : (watch).Inf s) (n : ℕ) :
    ∃ u z' i', Track u z' i' ∧ Preserves z z' ∧ n ≤ u.2.2 ∧ (watch).Inf u := by
  induction n with
  | zero => exact ⟨_, _, _, h, fun _ _ => id, Nat.zero_le _, hi⟩
  | succ n ih =>
    obtain ⟨_, _, _, h, hp, hle, hi⟩ := ih
    obtain ⟨_, _, hr, hm, hi⟩ := hi.unfold
    obtain ⟨_, _, h, hp', hle'⟩ := h.reach hr
    obtain ⟨_, h, hp'', hj⟩ := h.move hm
    exact ⟨_, _, _, h, (hp.trans hp').trans hp'', hj.symm ▸ Nat.succ_le_succ (hle.trans hle'), hi⟩

private theorem impossible (r : Rank) (h : Track s z i) (hr : Recorded z j r)
    (hi : (watch).Inf s) : False := by
  have next {s : RunState} {z i j r} (h : Track s z i) (hr : Recorded z j r) (hi : (watch).Inf s) :
      ∃ u z' i' r', Track u z' i' ∧ Recorded z' (j + 1) r' ∧ (watch).Inf u ∧ r'.child r := by
    obtain ⟨u, z', i', h', hp, hle, hi'⟩ := h.advance hi (j + 2)
    have hj : j + 1 < u.2.2 := hle
    obtain ⟨r', hr'⟩ := h'.full (j + 1) (lt_of_lt_of_le hj h'.atMost)
    exact ⟨u, z', i', r', h', hr', hi', h'.lower hj (hp _ _ hr) hr'⟩
  induction r generalizing s z i j with
  | leaf =>
    obtain ⟨_, _, _, _, _, _, _, h⟩ := next h hr hi
    exact h
  | branch f ih =>
    obtain ⟨_, _, _, _, h, hr, hi, n, rfl⟩ := next h hr hi
    exact ih n h hr hi

theorem rankedNoInfs :
    ¬ Infs machine sem observer {0} (start (Tree.dagger ranked ())) 0 := by
  intro hi
  have h : Track ({0}, start (Tree.dagger ranked ()), 0) initial 0 :=
    ⟨.ready (k := 0) Active.one rfl, startFit _, fun _ hj => (Nat.not_lt_zero _ hj).elim⟩
  obtain ⟨_, _, _, h, _, hle, hi⟩ := h.advance hi 1
  obtain ⟨r, hr⟩ := h.full 0 (hle.trans h.atMost)
  exact impossible r h hr hi

end Proofs

end SSA.Refinement.Uniform
