module

public import Silmaril.SSA.Refinement.RunUniformity.Budget.Defs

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

end Proofs

end SSA.Sys.MarkBudget
