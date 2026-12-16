module

public import Silmaril.SSA.RAMovingFrame.Defs

public section

namespace Silmaril.Proofs.SSA.RAMovingFrame

open _root_.SSA Nom SepAlg Machine RA Silmaril.SSA.RAMovingFrame

variable {A V : Type} [DecidableEq A] [Infinite A] [Nominal A V] {C : Clock A}
  {x τ : A} {U U' M M' : View A} {H K : Hist A V} {w u w' : Store A V}

omit [Infinite A] in
theorem behind_sup (h : Behind C U U') (m : Behind C M M') :
    Behind C (U ⊔ M) (U' ⊔ M') := by
  intro a
  change max (U'.ts a) (M'.ts a) ≤ C.time a (max (U.ts a) (M.ts a)) ∧
    (¬ C.loose a → max (U'.ts a) (M'.ts a) = C.time a (max (U.ts a) (M.ts a)))
  rw [(C.strict a).monotone.map_max]
  exact ⟨max_le_max (h a).1 (m a).1, fun n => congrArg₂ max ((h a).2 n) ((m a).2 n)⟩

omit [Infinite A] in
theorem behind_set (h : Behind C U U') (x : A) (t : ℕ) :
    Behind C (U.set x t) (U'.set x (C.time x t)) := by
  intro a
  by_cases e : a = x
  · subst a; simp
  · simpa [View.set_ts, e] using h a

theorem history_add (h : History C x H K) {t : ℕ} (free : H.msg t = none)
    (v : V) (hu : Behind C U U') :
    History C x (H.add t (v, U)) (K.add (C.time x t) (v, U')) := by
  have ne {a : ℕ} (e : a ≠ t) := (C.strict x).injective.ne e
  constructor
  · intro a b M e
    by_cases eq : a = t
    · subst a
      simp only [Hist.add_msg, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact ⟨U', by simp, hu⟩
    rw [Hist.add_msg_ne _ _ eq] at e
    obtain ⟨M', m, hm⟩ := h.hit e
    exact ⟨M', by rw [Hist.add_msg_ne _ _ (ne eq), m], hm⟩
  · intro a e
    have eq : a ≠ t := by rintro rfl; simp at e
    rw [Hist.add_msg_ne _ _ (ne eq)]
    exact h.vacant (by rwa [Hist.add_msg_ne _ _ eq] at e)
  · intro a e
    have eq : a + 1 ≠ t := by rintro rfl; simp at e
    exact h.succ a (by rwa [Hist.add_msg_ne _ _ eq] at e)
  · intro s b M e
    by_cases eq : s = C.time x t
    · subst s
      simp only [Hist.add_msg, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact ⟨t, v, U, by simp, Finset.subset_insert _ _, hu⟩
    rw [Hist.add_msg_ne _ _ eq] at e
    obtain ⟨a, b', M', m, hb, hm⟩ := h.cover e
    have diff : a ≠ t := by rintro rfl; rw [free] at m; cases m
    exact ⟨a, b', M', by rw [Hist.add_msg_ne _ _ diff, m], hb, hm⟩

theorem tracks_put (e : Tracks C w u) {a b : Option (Cell A V)} (k : Cells C x a b) :
    Tracks C (w.put x a) (u.put x b) := by
  intro y
  by_cases eq : y = x
  · subst y; simpa [Store.put_val] using k
  · simpa [Store.put_val, eq] using e y

theorem tracks_view (e : Tracks C w u) (h : w.val τ = some (.view U)) :
    ∃ U', u.val τ = some (.view U') ∧ Behind C U U' ∧ ∀ t, C.time τ t = t := by
  have k := e τ
  rw [h] at k
  generalize u.val τ = o at *
  cases k with | view p b => exact ⟨_, rfl, b, p⟩

theorem tracks_hist (e : Tracks C w u) (h : w.val x = some (.hist H)) :
    ∃ K, u.val x = some (.hist K) ∧ History C x H K := by
  have k := e x
  rw [h] at k
  generalize u.val x = o at *
  cases k with | hist m => exact ⟨_, rfl, m⟩

/-- Matching read, including the propagated message view. -/
theorem read_out (e : Tracks C w u) {v : V} (o : Out τ x (readF x) w v w') :
    ∃ u', Out τ x (readF x) u v u' ∧ Tracks C w' u' := by
  obtain ⟨ne, _, _, _, _, a, b, ⟨U, H, t, M, rfl, rfl, le, msg, rfl, rfl⟩, rfl⟩ := o
  obtain ⟨U', a', h, p⟩ := tracks_view e a
  obtain ⟨K, b', k⟩ := tracks_hist e b
  obtain ⟨M', m, hm⟩ := k.hit msg
  have le' := (h x).1.trans ((C.strict x).monotone le)
  exact ⟨_, ⟨ne, _, _, _, _, a', b', ⟨U', K, _, M', rfl, rfl, le', m, rfl, rfl⟩, rfl⟩,
    tracks_put (tracks_put e (.hist k)) (.view p (behind_sup h hm))⟩

/-- Any legal write, including writes into holes, has an embedded free timestamp. -/
theorem write_out (e : Tracks C w u) {v : V} {b : Unit}
    (o : Out τ x (writeF x v) w b w') :
    ∃ u', Out τ x (writeF x v) u b u' ∧ Tracks C w' u' := by
  obtain ⟨ne, _, _, _, _, a, b, ⟨U, H, t, rfl, rfl, lt, free, rfl, rfl⟩, rfl⟩ := o
  obtain ⟨U', a', h, p⟩ := tracks_view e a
  obtain ⟨K, b', k⟩ := tracks_hist e b
  have lt' := lt_of_le_of_lt (h x).1 (C.strict x lt)
  have hs := behind_set h x t
  exact ⟨_, ⟨ne, _, _, _, _, a', b', ⟨U', K, _, rfl, rfl, lt', k.vacant free, rfl, rfl⟩, rfl⟩,
    tracks_put (tracks_put e (.hist (history_add k free v hs))) (.view p hs)⟩

/-- The successor condition matters only on the successful branch of CAS. -/
theorem cas_out (e : Tracks C w u) {v v' : V} {b : Bool}
    (o : Out τ x (casF x v v') w b w') :
    ∃ u', Out τ x (casF x v v') u b u' ∧ Tracks C w' u' := by
  obtain ⟨ne, _, _, _, _, a, b, ⟨U, H, t, z, M, rfl, rfl, le, msg, alt⟩, rfl⟩ := o
  obtain ⟨U', a', h, p⟩ := tracks_view e a
  obtain ⟨K, b', k⟩ := tracks_hist e b
  obtain ⟨M', m, hm⟩ := k.hit msg
  have le' := (h x).1.trans ((C.strict x).monotone le)
  rcases alt with ⟨dif, rfl, rfl, rfl⟩ | ⟨eq, free, rfl, rfl, rfl⟩
  · exact ⟨_, ⟨ne, _, _, _, _, a', b',
      ⟨U', K, _, z, M', rfl, rfl, le', m, .inl ⟨dif, rfl, rfl, rfl⟩⟩, rfl⟩,
      tracks_put (tracks_put e (.hist k)) (.view p (behind_sup h hm))⟩
  · have hs := behind_set (behind_sup h hm) x (t + 1)
    have kh := history_add k free v' hs
    have fr := k.vacant free
    rw [k.succ t free] at hs kh fr
    exact ⟨_, ⟨ne, _, _, _, _, a', b',
      ⟨U', K, _, z, M', rfl, rfl, le', m, .inr ⟨eq, fr, rfl, rfl, rfl⟩⟩, rfl⟩,
      tracks_put (tracks_put e (.hist kh)) (.view p hs)⟩

theorem join_out (e : Tracks C w u) {b : Unit} (o : Out τ x joinF w b w') :
    ∃ u', Out τ x joinF u b u' ∧ Tracks C w' u' := by
  obtain ⟨ne, _, _, _, _, a, b, ⟨U, M, rfl, rfl, rfl, rfl⟩, rfl⟩ := o
  obtain ⟨U', a', h, p⟩ := tracks_view e a
  obtain ⟨M', b', m, q⟩ := tracks_view e b
  exact ⟨_, ⟨ne, _, _, _, _, a', b', ⟨U', M', rfl, rfl, rfl, rfl⟩, rfl⟩,
    tracks_put (tracks_put e (.absent q)) (.view p (behind_sup h m))⟩

end Silmaril.Proofs.SSA.RAMovingFrame
