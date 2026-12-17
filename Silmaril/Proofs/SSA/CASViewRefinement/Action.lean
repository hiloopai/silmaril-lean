module

public import Silmaril.SSA.CASViewRefinement.Defs

/-! Simulation of the physical actions of Neel Krishnaswami's atomic RA machine. -/

public section
namespace SSA.CASViewRefinement.Proofs

open Nom RAV
variable {A : Type} {h j : Hist A} {V W : RA.View A} {l : A} {x y : Val A}

theorem join_le [DecidableEq A] {U Z : RA.View A} (hv : V ≤ W) (hu : U ≤ Z) : V ⊔ U ≤ W ⊔ Z :=
  fun a => max_le_max (hv a) (hu a)

private theorem reads_below {t : ℕ} {e : Val A × RA.View A} (hv : V ≤ W) (hh : h.Le j)
    (hr : j.Reads (W.ts l) t e) :
    ∃ f, h.Reads (V.ts l) t f ∧ f.1 = e.1 ∧ f.2 ≤ e.2 := by
  have hn : h.msg t ≠ none := fun a => hr.ne_none ((hh.1 t).mp a)
  obtain ⟨f, hf⟩ := Option.ne_none_iff_exists'.mp hn
  exact ⟨f, ⟨hf, hr.2.imp ((hv l).trans ·) (·.trans hh.lastTs)⟩, hh.2 t f e hf hr.1⟩

private theorem add_le (hh : h.Le j) (hv : V ≤ W) (t : ℕ) (ht : 0 < t) (v : Val A) :
    (h.add t ht (v, V)).Le (j.add t ht (v, W)) := by
  constructor
  · intro s
    by_cases eq : s = t
    · subst s
      simp only [Hist.add_msg_self, Option.some_ne_none]
    · rw [Hist.add_msg_ne _ _ _ eq, Hist.add_msg_ne _ _ _ eq]
      exact hh.1 s
  · intro s e f he hf
    by_cases eq : s = t
    · subst s
      rw [Hist.add_msg_self] at he hf
      cases Option.some.inj he
      cases Option.some.inj hf
      exact ⟨rfl, hv⟩
    · rw [Hist.add_msg_ne _ _ _ eq] at he hf
      exact hh.2 s e f he hf

variable [DecidableEq A] {m n : Mem A}

private theorem insert_le (hm : MLe m n) (hh : h.Le j) (a : A) :
    MLe (m.insert a ⟨h⟩) (n.insert a ⟨j⟩) := by
  intro z
  by_cases eq : z = a
  · subst z
    rw [FMap.val_insert_self, FMap.val_insert_self]
    exact hh
  · rw [FMap.val_insert_of_ne _ eq _, FMap.val_insert_of_ne _ eq _]
    exact hm z

private def Updates {B : Type} (F : RA.View A → Hist A → Set ((B × RA.View A) × Hist A)) : Prop :=
  ∀ {V W h j b Z k}, V ≤ W → h.Le j → ((b, Z), k) ∈ F W j →
    ∃ U i, ((b, U), i) ∈ F V h ∧ U ≤ Z ∧ i.Le k

private theorem cas_updates : Updates (Atomic.casUpd l x y) := by
  rintro V W h j b Z k hv hh ⟨t, e, hr, choice⟩
  obtain ⟨f, hr', eq, hp⟩ := reads_below hv hh hr
  rcases choice with ⟨ne, out⟩ | ⟨he, free, out⟩
  · cases out
    exact ⟨_, _, ⟨t, f, hr', .inl ⟨eq ▸ ne, by rw [eq]⟩⟩, join_le hv hp, hh⟩
  · cases out
    have hu : Atomic.casVw l V f t ≤ Atomic.casVw l W e t := join_le (join_le hv hp) le_rfl
    exact ⟨_, _, ⟨t, f, hr', .inr ⟨eq.trans he, (hh.1 _).mpr free, rfl⟩⟩,
      hu, add_le hh hu _ _ _⟩

private theorem xchg_updates : Updates (Atomic.xchgUpd l y) := by
  rintro V W h j b Z k hv hh ⟨t, e, hr, free, out⟩
  obtain ⟨f, hr', eq, hp⟩ := reads_below hv hh hr
  cases out
  have hu : Atomic.casVw l V f t ≤ Atomic.casVw l W e t := join_le (join_le hv hp) le_rfl
  refine ⟨_, _, ⟨t, f, hr', (hh.1 _).mpr free, ?_⟩, hu, add_le hh hu _ _ _⟩
  rw [eq]

private theorem unshare_updates : Updates (Atomic.unsUpd l) := by
  rintro V W h j b Z k hv hh ⟨t, e, s, hs, hr, free, above, last, out⟩
  obtain ⟨f, hr', eq, hp⟩ := reads_below hv hh hr
  cases out
  have ha := join_le hv hp
  have hu := RA.View.set_le_set ha l s
  refine ⟨_, _, ⟨t, f, s, hs, hr', (hh.1 _).mpr free, (ha l).trans_lt above,
    hh.lastTs ▸ last, ?_⟩, hu, Hist.Le.one s hs e.1 hu⟩
  rw [eq]

variable [Infinite A] {B : Finset A} {Z : RA.View A} {p : Mem A}

private theorem acc_safe {R : Type} [Nominal A R] {F G : Hist A → Set (R × Hist A)}
    (hv : V ≤ W) (hm : MLe m n) (hs : Atomic.acc l V m F ≠ none) : Atomic.acc l W n G ≠ none := by
  obtain ⟨h, e, seen⟩ := Atomic.acc_ne_none hs
  obtain ⟨j, f, hh⟩ := hm.some e
  rw [Atomic.acc_some f (hh.firstTs.le.trans (seen.trans (hv l)))]
  exact Option.some_ne_none _

private theorem acc_step {R : Type} [Nominal A R] {b : R}
    {F : RA.View A → Hist A → Set ((R × RA.View A) × Hist A)} (update : Updates F)
    (hv : V ≤ W) (hm : MLe m n) (hs : Atomic.acc l V m (F V) ≠ none)
    (run : ∃ O, Atomic.acc l W n (F W) = some O ∧ Res.mk B ((b, Z), p) ∈ O ∧
      B ⊆ supp ((b, Z), p) ∧ Disjoint B (supp n)) :
    ∃ U q, (∃ O, Atomic.acc l V m (F V) = some O ∧ Res.mk B ((b, U), q) ∈ O ∧
      B ⊆ supp ((b, U), q) ∧ Disjoint B (supp m)) ∧ U ≤ Z ∧ MLe q p := by
  obtain ⟨h, e, seen⟩ := Atomic.acc_ne_none hs
  obtain ⟨j, f, hh⟩ := hm.some e
  obtain ⟨_, step, mem, sub, _⟩ := run
  obtain ⟨_, rfl, k, hk, rfl⟩ := Atomic.acc_mem f step mem sub
  obtain ⟨U, i, hi, hu, hl⟩ := update hv hh hk
  exact ⟨U, _, ⟨_, Atomic.acc_some e seen, ⟨_, _, hi, rfl⟩, Finset.empty_subset _,
    Finset.disjoint_empty_left _⟩, hu, insert_le hm hl l⟩

variable (k : (Atomic.asig A).Kind) (a : (Atomic.asig A).Arg k)

/-- A physical action that does not fault below cannot fault above. -/
theorem action_safe (hv : V ≤ W) (hm : MLe m n)
    (hs : (Atomic.mach A).step ⟨k, (a, V)⟩ m ≠ none) :
    (Atomic.mach A).step ⟨k, (a, W)⟩ n ≠ none := by
  cases k with
  | inl k => exact (msgOrder A).nofault k a hv hm hs
  | inr k =>
    cases k with
    | allocAt => exact (msgOrder A).nofault .alloc a hv hm hs
    | cas =>
      obtain ⟨l, x, y⟩ := a
      exact acc_safe hv hm hs
    | xchg =>
      obtain ⟨l, y⟩ := a
      exact acc_safe hv hm hs
    | unshare => exact acc_safe hv hm hs

/-- Match the reply and binder below, ordering the resulting view and every message. -/
theorem action_step {b : (Atomic.asig A).Ret k} (hv : V ≤ W) (hm : MLe m n)
    (hs : (Atomic.mach A).step ⟨k, (a, V)⟩ m ≠ none)
    (run : (Atomic.mach A).ActStep ⟨k, (a, W)⟩ n B (b, Z) p) :
    ∃ U q, (Atomic.mach A).ActStep ⟨k, (a, V)⟩ m B (b, U) q ∧ U ≤ Z ∧ MLe q p := by
  cases k with
  | inl k => exact (msgOrder A).step k a B b Z p hv hm hs run
  | inr k =>
    cases k with
    | allocAt => exact (msgOrder A).step .alloc a B b Z p hv hm hs run
    | cas =>
      obtain ⟨l, x, y⟩ := a
      exact acc_step (R := Val A ⊕ PUnit.{1}) cas_updates hv hm hs run
    | xchg =>
      obtain ⟨l, y⟩ := a
      exact acc_step (R := Val A) xchg_updates hv hm hs run
    | unshare => exact acc_step (R := Val A) unshare_updates hv hm hs run

end SSA.CASViewRefinement.Proofs
