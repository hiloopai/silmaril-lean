module

public import Silmaril.Proofs.SSA.LocalPoolUniformity.Observer

/-! Marks force arbitrarily long *validated* prefixes of the same run.
Ranks already chosen cannot change. This yields a well-founded descent. -/

public section

namespace SSA.LocalPoolUniformity.Proofs

open Nom SepAlg Pool Pool.PoolTraces.Uniformity
open scoped ProdAlg

private def Recorded (z : Share) (i : ℕ) (r : Rank) : Prop :=
  ∃ k, z.1.val.1.val k = some ⟨(i, .inl r)⟩

private structure Track (s : RunState) (z : Share) (i : ℕ) : Prop where
  live : Live false s.2.1 0 i
  fit : FitsAt sem s.2.1 (observer.part s.2.2) z
  full : ∀ j < i, ∃ r, Recorded z j r

variable {m : Mode} {s u : RunState} {z z' : Share} {i j : ℕ}

private theorem Track.atMost (h : Track s z i) : s.2.2 ≤ i :=
  (z.1.property _ (fitCheck h.fit)).1 _ (liveIndex h.live h.fit)

private theorem Track.lower (h : Track s z i) {r r' : Rank} (hj : j + 1 < s.2.2)
    (ha : Recorded z j r) (hb : Recorded z (j + 1) r') : r'.child r := by
  obtain ⟨a, ha⟩ := ha
  obtain ⟨b, hb⟩ := hb
  exact (z.1.property _ (fitCheck h.fit)).2 _ _ _ _ _ hj ha hb

private def Preserves (z z' : Share) : Prop := ∀ j r, Recorded z j r → Recorded z' j r

private theorem Preserves.trans {z''} (h : Preserves z z') (h' : Preserves z' z'') :
    Preserves z z'' := fun j r h₀ => h' j r (h j r h₀)

private theorem Track.step (h : Track s z i) (hs : (watch m).step s u) :
    ∃ z' i', Track u z' i' ∧ Preserves z z' ∧ s.2.2 ≤ u.2.2 := by
  obtain ⟨_, z', hl, hf, he, hd⟩ := h.live.step h.fit hs
  rcases hd with ⟨rfl, hw⟩ | ⟨rfl, k, l, v, hv, g, hc, hi⟩
  · have hpr : Preserves z z' := by simp only [Preserves, Recorded, hw, imp_self, implies_true]
    exact ⟨_, _, ⟨hl, hf, fun j hj => (h.full j hj).imp fun r hr => hpr j r hr⟩, hpr, he.ge⟩
  cases v with
  | inr _ => cases hv
  | inl r =>
    have hpr : Preserves z z' := by
      rintro j r ⟨a, ha⟩
      rw [clockMap hc] at ha
      exact ⟨a, extendsMap (join_comm hi).1 ha⟩
    refine ⟨_, _, ⟨hl, hf, fun j hj => ?_⟩, hpr, he.ge⟩
    by_cases hji : j = i
    · subst j
      exact ⟨r, l, ticketIn hi⟩
    · exact (h.full j (by omega)).imp fun r hr => hpr j r hr

private theorem Track.move (h : Track s z i) {a} (hm : (watch m).move s a u) :
    ∃ z', Track u z' i ∧ Preserves z z' ∧ u.2.2 = s.2.2 + 1 := by
  cases hm with
  | mk _ he hM hF _ =>
    obtain ⟨_, _, rfl, _, hj⟩ := he
    obtain rfl := hM.quiet_inv.1
    obtain ⟨z', hf⟩ := hF
    have hpr : Preserves z z' := by
      simp only [Preserves, Recorded, sameLedger h.fit hf, imp_self, implies_true]
    exact ⟨_, ⟨h.live, hf, fun j hj => (h.full j hj).imp fun r hr => hpr j r hr⟩, hpr, hj⟩

private theorem Track.reach (h : Track s z i) (hr : (watch m).Reach s u) :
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

private theorem Track.advance (h : Track s z i) (hi : (watch m).Inf s) (n : ℕ) :
    ∃ u z' i', Track u z' i' ∧ Preserves z z' ∧ n ≤ u.2.2 ∧ (watch m).Inf u := by
  induction n with
  | zero => exact ⟨_, _, _, h, fun _ _ => id, Nat.zero_le _, hi⟩
  | succ n ih =>
    obtain ⟨_, _, _, h, hp, hle, hi⟩ := ih
    obtain ⟨_, _, hr, hm, hi⟩ := hi.unfold
    obtain ⟨_, _, h, hp', hle'⟩ := h.reach hr
    obtain ⟨_, h, hp'', hj⟩ := h.move hm
    exact ⟨_, _, _, h, (hp.trans hp').trans hp'', hj.symm ▸ Nat.succ_le_succ (hle.trans hle'), hi⟩

private theorem impossible (r : Rank) (h : Track s z i) (hr : Recorded z j r)
    (hi : (watch m).Inf s) : False := by
  have next {s : RunState} {z i j r} (h : Track s z i) (hr : Recorded z j r) (hi : (watch m).Inf s) :
      ∃ u z' i' r', Track u z' i' ∧ Recorded z' (j + 1) r' ∧ (watch m).Inf u ∧ r'.child r := by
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

theorem rankedNoInfs (m : Mode) :
    ¬ Infs (engine m) sem observer {0} (start (Tree.dagger ranked ())) 0 := by
  intro hi
  have h : Track ({0}, start (Tree.dagger ranked ()), 0) (emptyLedger, emp) 0 :=
    ⟨.ready (k := 0) Active.one rfl, startFit _, fun _ hj => (Nat.not_lt_zero _ hj).elim⟩
  obtain ⟨_, _, _, h, _, hle, hi⟩ := h.advance hi 1
  obtain ⟨r, hr⟩ := h.full 0 (hle.trans h.atMost)
  exact impossible r h hr hi

end SSA.LocalPoolUniformity.Proofs
