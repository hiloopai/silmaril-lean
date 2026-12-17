module

public import Silmaril.SSA.Refinement.RunUniformity.Budget.Defs

import Mathlib.Data.Nat.Find

/-!
# Finite delay bounds for infinitely marked runs

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6, refinement §4.14
and ghost code, “`fix-unif` and `fix-sim` on the order on runs”, revision
`aec6fb553e800aebde68380dab7b86ef6da49fba`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Sys.MarkBudget

variable {Z : Type*}

namespace Proofs

variable {U : Sys Z} {s t : Z} {b : ℕ → ℕ} {i k n : ℕ}

private theorem of_reach (p : U.Reach s t) {v} (h : U.move t true v) : ∃ k, Gap U k s v := by
  induction p using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, .mark h⟩
  | head a _ ih => obtain ⟨k, hk⟩ := ih; exact ⟨k + 1, .wait a hk⟩

private theorem to_reach (h : Gap U k s t) : ∃ a, U.Reach s a ∧ U.move a true t := by
  induction h with
  | mark m => exact ⟨_, .refl _, m⟩
  | wait u _ ih =>
    obtain ⟨a, p, m⟩ := ih
    exact ⟨a, Relation.ReflTransGen.head u p, m⟩

theorem bounded_of_inf (h : U.Inf s) : Bounded U s := by
  obtain ⟨I, hs, more⟩ := h
  have advance : ∀ x : {x // I x}, ∃ (k : ℕ) (y : {y // I y}), Gap U k x.val y.val := by
    intro x
    obtain ⟨a, z, r, m, hz⟩ := more _ x.property
    obtain ⟨k, hk⟩ := of_reach r m
    exact ⟨k, ⟨z, hz⟩, hk⟩
  choose d next legal using advance
  let r : ℕ → {x // I x} := Nat.rec ⟨s, hs⟩ (fun _ x => next x)
  have finite : ∀ n i, Prefix U (fun j => d (r j)) i n (r i).val := by
    intro n
    induction n with
    | zero => exact fun _ => trivial
    | succ n ih => exact fun i => ⟨(r (i + 1)).val, legal (r i), ih (i + 1)⟩
  exact ⟨_, fun n => finite n 0⟩

private theorem transfer_edge {R : Z → Z → Prop} (sim : U.Sim U R)
    {x} (hx : R s x) (edge : U.tr s t) : ∃ v, U.tr x v ∧ R t v := by
  rcases edge with a | ⟨b, a⟩
  · obtain ⟨v, m, r⟩ := sim.step _ _ _ hx a
    exact ⟨v, .inl m, r⟩
  · obtain ⟨b', v, m, _, r⟩ := sim.move _ _ _ _ hx a
    exact ⟨v, .inr ⟨b', m⟩, r⟩

private theorem transfer_gap {R : Z → Z → Prop} (sim : U.Sim U R) (p : Gap U k s t)
    {x} (hx : R s x) : ∃ y, Gap U k x y ∧ R t y := by
  induction p generalizing x with
  | mark m =>
    obtain ⟨b, y, a, hb, rel⟩ := sim.move _ _ _ _ hx m
    rw [hb rfl] at a
    exact ⟨y, .mark a, rel⟩
  | wait edge _ ih =>
    obtain ⟨v, hv, rel⟩ := transfer_edge sim hx edge
    obtain ⟨y, p, hy⟩ := ih rel
    exact ⟨y, .wait hv p, hy⟩

private theorem transfer_prefix {R : Z → Z → Prop} (sim : U.Sim U R)
    (rel : R s t) (p : Prefix U b i n s) : Prefix U b i n t := by
  induction n generalizing i s t with
  | zero => trivial
  | succ n ih =>
    obtain ⟨a, m, h⟩ := p
    obtain ⟨v, hv, r⟩ := transfer_gap sim m rel
    exact ⟨v, hv, ih r h⟩

private def Often (P : ℕ → Prop) : Prop := ∀ j, ∃ n, j ≤ n ∧ P n

private theorem often_or {P Q : ℕ → Prop} (h : Often (fun n => P n ∨ Q n)) : Often P ∨ Often Q := by
  by_cases hP : Often P
  · exact .inl hP
  right
  unfold Often at hP
  push Not at hP
  obtain ⟨j, hj⟩ := hP
  intro k
  obtain ⟨n, hn, hp⟩ := h (max j k)
  exact ⟨n, (le_max_right _ _).trans hn, hp.resolve_left (hj n ((le_max_left _ _).trans hn))⟩

private theorem finite_choice {P : Z → ℕ → Prop} (F : Finset Z)
    (h : Often (fun n => ∃ x ∈ F, P x n)) : ∃ x ∈ F, Often (P x) := by
  classical
  induction F using Finset.induction_on with
  | empty => obtain ⟨_, _, _, hx, _⟩ := h 0; simp at hx
  | insert x F _ ih =>
    simp only [Finset.exists_mem_insert] at h
    rcases often_or h with p | q
    · exact ⟨x, Finset.mem_insert_self _ _, p⟩
    · obtain ⟨y, hy, p⟩ := ih q
      exact ⟨y, Finset.mem_insert_of_mem hy, p⟩

private theorem select {edge : Z → Prop} (rep : FiniteReps U edge) {P : Z → ℕ → Prop}
    (pres : ∀ {R x y n}, U.Sim U R → R x y → P x n → P y n)
    (h : Often (fun n => ∃ x, edge x ∧ P x n)) : ∃ x, edge x ∧ Often (P x) := by
  obtain ⟨F, cover⟩ := rep
  have q : Often (fun n => ∃ x ∈ F, edge x ∧ P x n) := by
    intro j
    obtain ⟨n, hj, t, e, p⟩ := h j
    obtain ⟨v, hv, a, R, sim, rel⟩ := cover t e
    exact ⟨n, hj, v, hv, a, pres sim rel p⟩
  obtain ⟨v, _, hv⟩ := finite_choice F q
  obtain ⟨_, _, a, _⟩ := hv 0
  refine ⟨v, a, fun j => ?_⟩
  obtain ⟨n, hn, _, p⟩ := hv j
  exact ⟨n, hn, p⟩

variable {init : Z}
    (reps : ∀ x, U.Reach init x → FiniteReps U (U.tr x) ∧ FiniteReps U (U.move x true))

include reps in
private theorem advance (r : U.Reach init s)
    (h : Often (fun n => ∃ t, Gap U k s t ∧ Prefix U b i n t)) :
    ∃ t, Gap U k s t ∧ Often (fun n => Prefix U b i n t) := by
  induction k using Nat.strong_induction_on generalizing s with
  | ind k ih =>
    have cases' : Often (fun n => (∃ t, U.move s true t ∧ Prefix U b i n t) ∨
        (∃ x, U.tr s x ∧ 0 < k ∧ ∃ t, Gap U (k - 1) x t ∧ Prefix U b i n t)) := by
      intro j
      obtain ⟨n, hn, t, p, ok⟩ := h j
      cases p with
      | mark a => exact ⟨n, hn, .inl ⟨t, a, ok⟩⟩
      | wait a m => exact ⟨n, hn, .inr ⟨_, a, Nat.zero_lt_succ _, t, m, ok⟩⟩
    rcases often_or cases' with now | later
    · obtain ⟨v, e, p⟩ := select (P := fun t n => Prefix U b i n t) (reps s r).2
        (fun sim rel q => transfer_prefix sim rel q) now
      exact ⟨v, .mark e, p⟩
    · obtain ⟨_, _, _, _, pos, _⟩ := later 0
      have more : Often (fun n => ∃ x, U.tr s x ∧ ∃ t, Gap U (k - 1) x t ∧ Prefix U b i n t) := by
        intro j
        obtain ⟨n, hn, x, a, _, y⟩ := later j
        exact ⟨n, hn, x, a, y⟩
      obtain ⟨x, a, p⟩ := select (reps s r).1 (by
        rintro R u v n sim rel ⟨t, g, e⟩
        obtain ⟨y, hy, hr⟩ := transfer_gap sim g rel
        exact ⟨y, hy, transfer_prefix sim hr e⟩) more
      obtain ⟨t, m, p⟩ := ih (k - 1) (by omega) (Relation.ReflTransGen.tail r a) p
      exact ⟨t, by simpa only [Nat.sub_add_cancel pos] using Gap.wait a m, p⟩

include reps in
theorem inf_iff_bounded : U.Inf init ↔ Bounded U init := by
  refine ⟨bounded_of_inf, ?_⟩
  rintro ⟨b, all⟩
  refine ⟨fun x => U.Reach init x ∧ ∃ i, Often (fun n => Prefix U b i n x),
    ⟨.refl _, 0, fun j => ⟨j, le_rfl, all j⟩⟩, ?_⟩
  rintro x ⟨r, i, h⟩
  have many : Often (fun n => ∃ t, Gap U (b i) x t ∧ Prefix U b (i + 1) n t) := by
    intro j
    obtain ⟨_ | n, hn, p⟩ := h (j + 1)
    · omega
    · exact ⟨n, Nat.le_of_succ_le_succ hn, p⟩
  obtain ⟨v, g, hv⟩ := advance reps r many
  obtain ⟨a, p, m⟩ := to_reach g
  exact ⟨a, v, p, m, (r.trans p).trans (Reach.move m), i + 1, hv⟩

theorem can_le {j} (c : Can U n s) (le : j ≤ n) : Can U j s := by
  induction c generalizing j with
  | zero => cases Nat.eq_zero_of_le_zero le; exact .zero
  | pre a _ ih => exact .pre a (ih le)
  | more m _ ih =>
    cases j with
    | zero => exact .zero
    | succ j => exact .more m (ih (Nat.le_of_succ_le_succ le))

private theorem can_transfer {R : Z → Z → Prop} (sim : U.Sim U R)
    (rel : R s t) (c : Can U n s) : Can U n t := by
  induction c generalizing t with
  | zero => exact .zero
  | more e _ ih =>
    obtain ⟨b, _, m, hb, r⟩ := sim.move _ _ _ _ rel e
    rw [hb rfl] at m
    exact .more m (ih r)
  | pre a _ ih =>
    obtain ⟨_, e, r⟩ := transfer_edge sim rel a
    exact .pre e (ih r)

private theorem pre_of_gap (g : Gap U k s t) (c : Can U n t) : Can U (n + 1) s := by
  induction g with
  | mark m => exact .more m c
  | wait a _ ih => exact .pre a (ih c)

private theorem prefix_can (p : Prefix U b i n s) : Can U n s := by
  induction n generalizing s i with
  | zero => exact .zero
  | succ n ih =>
    obtain ⟨t, g, c⟩ := p
    exact pre_of_gap g (ih c)

private theorem constant_prefix (c : Can U n s) :
    ∃ k, ∀ l ≥ k, ∀ i, Prefix U (fun _ => l) i n s := by
  induction c with
  | zero => exact ⟨0, fun _ _ _ => trivial⟩
  | more m _ ih =>
    obtain ⟨k, p⟩ := ih
    exact ⟨k, fun l hl i => ⟨_, .mark m, p l hl (i + 1)⟩⟩
  | @pre n s t e c ih =>
    cases n with
    | zero => exact ⟨0, fun _ _ _ => trivial⟩
    | succ n =>
      obtain ⟨k, p⟩ := ih
      refine ⟨k + 1, ?_⟩
      rintro (_ | l) hl i
      · omega
      obtain ⟨v, g, tail⟩ := p l (by omega) i
      have raiseGap : ∀ {j x y}, Gap U j x y → Gap U (j + 1) x y := by
        intro j x y a
        induction a with
        | mark m => exact .mark m
        | wait a _ step => exact .wait a step
      have raise : ∀ {n i x}, Prefix U (fun _ => l) i n x → Prefix U (fun _ => l + 1) i n x := by
        intro j
        induction j with
        | zero => exact fun _ => trivial
        | succ j ih =>
          rintro i x ⟨w, gap, rest⟩
          exact ⟨w, raiseGap gap, ih rest⟩
      exact ⟨v, .wait e g, raise tail⟩

theorem many_iff : Many U s ↔ ∀ n, ∃ b, Prefix U b 0 n s := by
  constructor
  · intro h n
    obtain ⟨k, p⟩ := constant_prefix (h n)
    exact ⟨_, p k le_rfl 0⟩
  · intro h n
    obtain ⟨_, p⟩ := h n
    exact prefix_can p

private theorem next_many (h : Many U s) (rep : FiniteReps U (U.tr s)) :
    ∃ t, U.tr s t ∧ Many U t := by
  have many : Often (fun n => ∃ t, U.tr s t ∧ Can U n t) := by
    intro j
    cases h (j + 1) with
    | more e c => exact ⟨j, le_rfl, _, .inr ⟨true, e⟩, c⟩
    | pre e c => exact ⟨j + 1, Nat.le_succ _, _, e, c⟩
  obtain ⟨t, e, ht⟩ := select (P := fun x n => Can U n x) rep (fun r p c => can_transfer r p c) many
  refine ⟨t, e, fun j => ?_⟩
  obtain ⟨_, hj, c⟩ := ht j
  exact can_le c hj

/-- In a failing test the coinduction on states with arbitrarily
many marks must get trapped before its next marked move. -/
private theorem trap (h : Many U s) (no : ¬ U.Inf s) :
    ∃ t, U.Reach s t ∧ Many U t ∧ ∀ v w, U.Reach t v → U.move v true w → ¬ Many U w := by
  by_contra! fail
  apply no
  refine ⟨fun v => U.Reach s v ∧ Many U v, ⟨.refl _, h⟩, ?_⟩
  rintro t ⟨r, ht⟩
  obtain ⟨v, w, a, m, hw⟩ := fail t r ht
  exact ⟨v, w, a, m, (r.trans a).trans (Reach.move m), hw⟩

theorem stall_of_failure (h : Many U s) (no : ¬ U.Inf s)
    (rep : ∀ t, U.Reach s t → FiniteReps U (U.tr t)) (rank : Z → ℕ)
    (step : ∀ v w, U.step v w → rank w ≤ rank v)
    (quiet : ∀ v w, U.move v false w → rank w < rank v) : Stall U s := by
  classical
  obtain ⟨t, r, ht, lose⟩ := trap h no
  have existsRank : ∃ k, ∃ v, U.Reach t v ∧ Many U v ∧ rank v = k :=
    ⟨_, t, .refl _, ht, rfl⟩
  let P := fun v => U.Reach t v ∧ Many U v ∧ rank v = Nat.find existsRank
  obtain ⟨a, ha⟩ := Nat.find_spec existsRank
  have advance : ∀ v : {v // P v}, ∃ w : {w // P w}, U.step v.val w.val := by
    rintro ⟨v, p, hv, k⟩
    obtain ⟨w, e, hw⟩ := next_many hv (rep v (r.trans p))
    have q : U.Reach t w := Relation.ReflTransGen.tail p e
    have min : Nat.find existsRank ≤ rank w := Nat.find_min' existsRank ⟨w, q, hw, rfl⟩
    rcases e with e | ⟨_ | _, e⟩
    · exact ⟨⟨w, q, hw, le_antisymm ((step v w e).trans_eq k) min⟩, e⟩
    · exact (not_lt_of_ge min ((quiet v w e).trans_eq k)).elim
    · exact (lose v w p e hw).elim
  choose next legal using advance
  let xs : ℕ → {v // P v} := Nat.rec ⟨a, ha⟩ (fun _ v => next v)
  exact ⟨fun i => (xs i).val, r.trans ha.1, fun i => ⟨legal (xs i), (xs i).property.2.1⟩,
    fun v w p => lose v w (ha.1.trans p)⟩

end Proofs

end SSA.Sys.MarkBudget
