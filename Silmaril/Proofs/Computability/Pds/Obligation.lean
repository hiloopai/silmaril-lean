module

public import Silmaril.Computability.Pds.Obligation.Defs
public import Silmaril.Proofs.Computability.Pds.Saturation
public import Silmaril.Proofs.Computability.Pds.Reduction

public section

namespace Silmaril.Proofs.Computability.Pds.Obligation

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Saturation
open Silmaril.Computability.Pds.Obligation

universe u v w

variable {S : Type u} {Γ : Type v} {α : Type w}

section Canon

variable [DecidableEq S]

/-! ## The algebra of canonical obligation sets

`canon states` is a `List.filter` over `states`, so two obligation sets with the same members
*within* `states` canonicalize to the literally same list. That is what lets the fold
canonicalize at every step without changing the result. -/

theorem canon_eq_of_mem_iff {states l m : List S}
    (h : ∀ x ∈ states, (x ∈ l ↔ x ∈ m)) : canon states l = canon states m := by
  simp only [canon]
  exact List.filter_congr fun x hx => by simp [h x hx]

theorem canon_idem (states l : List S) : canon states (canon states l) = canon states l :=
  canon_eq_of_mem_iff fun x hx => by simp [mem_canon_iff, hx]

theorem canon_append_canon_left (states l m : List S) :
    canon states (canon states l ++ m) = canon states (l ++ m) :=
  canon_eq_of_mem_iff fun x hx => by simp [mem_canon_iff, hx]

theorem canon_assoc (states a l m : List S) :
    canon states (a ++ canon states l ++ m) = canon states (a ++ (l ++ m)) :=
  canon_eq_of_mem_iff fun x hx => by
    simp only [List.mem_append, mem_canon_iff, hx, true_and]
    tauto

theorem canon_nil (states : List S) : canon states ([] : List S) = [] := by simp [canon]

theorem canon_self_of_mem {states : List S} {l : List S} {T : List S}
    (h : T = canon states l) : T = canon states T := by
  rw [h, canon_idem]

/-! ## Tables -/

theorem tableLookup_map {states : List S} {f : S → List (List S)} {q : S}
    (hq : q ∈ states) : tableLookup (states.map fun x => (x, f x)) q = f q := by
  induction states with
  | nil => simp at hq
  | cons x xs ih =>
    by_cases hx : x = q
    · subst hx; simp [tableLookup]
    · have hq' : q ∈ xs := by
        rcases List.mem_cons.1 hq with rfl | h
        · exact absurd rfl hx
        · exact h
      rw [List.map_cons, tableLookup, ite_eq_right hx]
      exact ih hq'

theorem tableLookup_eq_nil_of_not_mem {states : List S} {f : S → List (List S)} {q : S}
    (hq : q ∉ states) : tableLookup (states.map fun x => (x, f x)) q = [] := by
  induction states with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, tableLookup, ite_eq_right (by intro h; exact hq (by simp [h]))]
    exact ih fun h => hq (by simp [h])

/-! ## The incremental fold -/

theorem mem_joinStep_iff {states : List S} {acc opts : List (List S)} {T : List S} :
    T ∈ joinStep states acc opts ↔
      ∃ a ∈ acc, ∃ o ∈ opts, T = canon states (a ++ o) := by
  simp only [joinStep, List.mem_dedup, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨a, ha, o, ho, rfl⟩; exact ⟨a, ha, o, ho, rfl⟩
  · rintro ⟨a, ha, o, ho, rfl⟩; exact ⟨a, ha, o, ho, rfl⟩

theorem joinStep_nodup {states : List S} {acc opts : List (List S)} :
    (joinStep states acc opts).Nodup := List.nodup_dedup _

theorem joinStep_canonical {states : List S} {acc opts : List (List S)} :
    ∀ T ∈ joinStep states acc opts, T = canon states T := by
  intro T hT
  obtain ⟨a, -, o, -, h⟩ := mem_joinStep_iff.1 hT
  exact canon_self_of_mem h

/-- **The master fold lemma.** Folding a list of items, each contributing the
canonicalizations of an abstract relation's values, yields exactly the canonicalizations of
the pointwise unions. Stated for an arbitrary index type so that both the per-suffix table
and the optimized saturation round use it. -/
theorem mem_joinAll_iff {states : List S} {opts : α → List (List S)}
    {R : α → List S → Prop} :
    ∀ (as : List α) (acc : List (List S)),
      (∀ a ∈ as, ∀ T, T ∈ opts a ↔ ∃ T', R a T' ∧ T = canon states T') →
      (∀ a ∈ acc, a = canon states a) →
      ∀ T : List S,
        (T ∈ joinAll states opts as acc ↔
          ∃ a0 ∈ acc, ∃ parts, List.Forall₂ R as parts ∧
            T = canon states (a0 ++ parts.flatten)) := by
  intro as
  induction as with
  | nil =>
    intro acc _ hcanon T
    simp only [joinAll]
    constructor
    · intro hT
      exact ⟨T, hT, [], .nil, by simpa using (hcanon T hT)⟩
    · rintro ⟨a0, ha0, parts, hparts, rfl⟩
      cases hparts
      rw [show canon states (a0 ++ List.flatten []) = a0 from by
        simpa using (hcanon a0 ha0).symm]
      exact ha0
  | cons a as ih =>
    intro acc hopts hcanon T
    rw [joinAll]
    rw [ih (joinStep states acc (opts a)) (fun b hb => hopts b (by simp [hb]))
      (fun x hx => joinStep_canonical x hx) T]
    constructor
    · rintro ⟨b, hb, parts, hparts, rfl⟩
      obtain ⟨a0, ha0, o, ho, rfl⟩ := mem_joinStep_iff.1 hb
      obtain ⟨T₁, hT₁, rfl⟩ := (hopts a (by simp) o).1 ho
      refine ⟨a0, ha0, T₁ :: parts, .cons hT₁ hparts, ?_⟩
      rw [canon_append_canon_left, canon_assoc]
      simp
    · rintro ⟨a0, ha0, parts, hparts, rfl⟩
      cases hparts with
      | @cons _ T₁ _ parts' h1 h2 =>
        refine ⟨canon states (a0 ++ canon states T₁), ?_, parts', h2, ?_⟩
        · exact mem_joinStep_iff.2 ⟨a0, ha0, canon states T₁,
            (hopts a (by simp) _).2 ⟨T₁, h1, rfl⟩, rfl⟩
        · rw [canon_append_canon_left, canon_assoc]
          simp

theorem joinAll_canonical {states : List S} {opts : α → List (List S)} :
    ∀ (as : List α) (acc : List (List S)), (∀ a ∈ acc, a = canon states a) →
      ∀ T ∈ joinAll states opts as acc, T = canon states T := by
  intro as
  induction as with
  | nil => intro acc hcanon T hT; exact hcanon T hT
  | cons a as ih =>
    intro acc _ T hT
    exact ih _ (fun x hx => joinStep_canonical x hx) T (by rwa [joinAll] at hT)

/-! ## Cardinality

Every accumulator and every table entry is a deduplicated list of canonical subsets of the
state list, so it has at most `2 ^ |states|` elements. -/

/-- **The cardinality bound.** A deduplicated list of canonical obligation sets is no longer
than the number of subsets of the state list. -/
theorem length_le_two_pow {states : List S} {l : List (List S)} (hnodup : l.Nodup)
    (hcanon : ∀ T ∈ l, T = canon states T) : l.length ≤ 2 ^ states.length := by
  rw [← List.length_sublists states]
  refine hnodup.length_le_of_subset fun T hT => ?_
  rw [List.mem_sublists, hcanon T hT]
  exact canon_sublist

theorem joinStep_length_le {states : List S} {acc opts : List (List S)} :
    (joinStep states acc opts).length ≤ 2 ^ states.length :=
  length_le_two_pow joinStep_nodup fun _ h => joinStep_canonical _ h

theorem joinAll_nodup_length_le {states : List S} {opts : α → List (List S)} :
    ∀ (as : List α) (acc : List (List S)), acc.Nodup →
      (∀ a ∈ acc, a = canon states a) → acc.length ≤ 2 ^ states.length →
      (joinAll states opts as acc).Nodup ∧
        (joinAll states opts as acc).length ≤ 2 ^ states.length := by
  intro as
  induction as with
  | nil => intro acc hnodup _ hlen; exact ⟨hnodup, hlen⟩
  | cons a as ih =>
    intro acc _ _ _
    rw [joinAll]
    exact ih _ joinStep_nodup (fun x hx => joinStep_canonical x hx) joinStep_length_le

theorem joinStart_canonical {states : List S} :
    ∀ a ∈ joinStart states, a = canon states a := by
  intro a ha
  rw [show a = canon states ([] : List S) from by simpa [joinStart] using ha]
  exact (canon_idem states []).symm

theorem joinStart_nodup {states : List S} : (joinStart states).Nodup := by
  simp [joinStart]

theorem joinStart_length_le {states : List S} :
    (joinStart states).length ≤ 2 ^ states.length := by
  simp only [joinStart, List.length_cons, List.length_nil]
  exact Nat.one_le_two_pow

end Canon

/-! ## The dynamic program computes `Leads` -/

section Dp

variable [DecidableEq S] [DecidableEq Γ]

omit [DecidableEq S] [DecidableEq Γ] in
theorem leads_cons_iff {A : Automaton S Γ} {q : S} {γ : Γ} {w : List Γ} {T : List S} :
    A.Leads q (γ :: w) T ↔
      ∃ e ∈ A.edges, e.source = q ∧ e.letter = γ ∧
        ∃ parts, A.LeadsEach e.targets w parts ∧ T = parts.flatten := by
  constructor
  · intro h
    cases h with
    | cons e he hsource hletter hparts => exact ⟨e, he, hsource, hletter, _, hparts, rfl⟩
  · rintro ⟨e, he, hsource, hletter, parts, hparts, rfl⟩
    exact .cons e he hsource hletter hparts

theorem mem_edgesFrom_iff {A : Automaton S Γ} {q : S} {γ : Γ} {e : Edge S Γ} :
    e ∈ edgesFrom A q γ ↔ e ∈ A.edges ∧ e.source = q ∧ e.letter = γ := by
  simp [edgesFrom, List.mem_filter]

theorem leadSetsDp_eq_nil_of_not_mem {states : List S} {A : Automaton S Γ} {q : S}
    (hq : q ∉ states) : ∀ w : List Γ, leadSetsDp states A q w = [] := by
  intro w
  cases w with
  | nil => exact tableLookup_eq_nil_of_not_mem hq
  | cons γ w => exact tableLookup_eq_nil_of_not_mem hq

theorem leadSetsDp_canonical {states : List S} {A : Automaton S Γ} :
    ∀ (w : List Γ) (q : S), ∀ T ∈ leadSetsDp states A q w, T = canon states T := by
  intro w q T hT
  by_cases hq : q ∈ states
  · cases w with
    | nil =>
      rw [leadSetsDp, leadTable, baseTable, tableLookup_map hq, List.mem_singleton] at hT
      exact canon_self_of_mem hT
    | cons γ w =>
      rw [leadSetsDp, leadTable, layer, tableLookup_map hq, List.mem_dedup,
        List.mem_flatMap] at hT
      obtain ⟨e, -, hT⟩ := hT
      exact joinAll_canonical _ _ joinStart_canonical T hT
  · rw [leadSetsDp_eq_nil_of_not_mem hq] at hT
    simp at hT

theorem leadSetsDp_nodup {states : List S} {A : Automaton S Γ} (w : List Γ) (q : S) :
    (leadSetsDp states A q w).Nodup := by
  by_cases hq : q ∈ states
  · cases w with
    | nil =>
      rw [leadSetsDp, leadTable, baseTable, tableLookup_map hq]
      simp
    | cons γ w =>
      rw [leadSetsDp, leadTable, layer, tableLookup_map hq]
      exact List.nodup_dedup _
  · rw [leadSetsDp_eq_nil_of_not_mem hq]
    simp

/-- **The dynamic program computes exactly `Leads`**, up to the canonicalization of the
obligation set. The hypothesis is the standing invariant that every edge's obligations lie
in the state list. -/
theorem mem_leadSetsDp_iff {states : List S} {A : Automaton S Γ}
    (hstates : ∀ e ∈ A.edges, ∀ q ∈ e.targets, q ∈ states) :
    ∀ (w : List Γ) (q : S), q ∈ states → ∀ T : List S,
      (T ∈ leadSetsDp states A q w ↔ ∃ T', A.Leads q w T' ∧ T = canon states T') := by
  intro w
  induction w with
  | nil =>
    intro q hq T
    rw [leadSetsDp, leadTable, baseTable, tableLookup_map hq, List.mem_singleton]
    constructor
    · intro h; exact ⟨[q], .nil, h⟩
    · rintro ⟨T', hT', rfl⟩
      rw [Automaton.leads_nil_iff.1 hT']
  | cons γ w ih =>
    intro q hq T
    rw [leadSetsDp, leadTable, layer, tableLookup_map hq, List.mem_dedup, List.mem_flatMap]
    simp only [leads_cons_iff]
    constructor
    · rintro ⟨e, he, hT⟩
      obtain ⟨hemem, hsource, hletter⟩ := mem_edgesFrom_iff.1 he
      obtain ⟨a0, ha0, parts, hparts, rfl⟩ :=
        (mem_joinAll_iff (R := fun t T' => A.Leads t w T') e.targets (joinStart states)
          (fun t ht T' => ih t (hstates e hemem t ht) T') joinStart_canonical T).1 hT
      refine ⟨parts.flatten, ⟨e, hemem, hsource, hletter, parts,
        leadsEach_iff_forall₂.2 hparts, rfl⟩, ?_⟩
      rw [show a0 = ([] : List S) from by simpa [joinStart, canon_nil] using ha0]
      simp
    · rintro ⟨T', ⟨e, hemem, hsource, hletter, parts, hparts, rfl⟩, rfl⟩
      refine ⟨e, mem_edgesFrom_iff.2 ⟨hemem, hsource, hletter⟩, ?_⟩
      refine (mem_joinAll_iff (R := fun t T' => A.Leads t w T') e.targets (joinStart states)
        (fun t ht T' => ih t (hstates e hemem t ht) T') joinStart_canonical _).2
        ⟨canon states [], by simp [joinStart], parts,
          leadsEach_iff_forall₂.1 hparts, ?_⟩
      rw [canon_nil]
      simp

/-- **Every table entry has at most `2 ^ |states|` elements.** -/
theorem leadSetsDp_length_le {states : List S} {A : Automaton S Γ} (w : List Γ) (q : S) :
    (leadSetsDp states A q w).length ≤ 2 ^ states.length :=
  length_le_two_pow (leadSetsDp_nodup w q) fun _ h => leadSetsDp_canonical w q _ h

end Dp

/-! ## The cost recurrence, bounded

`joinStepCost` charges one join per pair and one comparison per pair of results for the
deduplication; the layer and table costs sum those. These bounds are closed forms for those
**definitions**. They are not measurements, and nothing charges them to a machine. -/

section Cost

variable [DecidableEq S] [DecidableEq Γ]

omit [DecidableEq Γ] in
/-- **The fold's cost recurrence, in closed form**: one bounded step per item. -/
theorem joinAllCost_le {states : List S} {opts : α → List (List S)} {N : Nat}
    (hN : 2 ^ states.length ≤ N) (hopts : ∀ a, (opts a).length ≤ N) :
    ∀ (as : List α) (acc : List (List S)), acc.length ≤ N →
      joinAllCost states opts as acc ≤ as.length * stepBound N := by
  intro as
  induction as with
  | nil => intro acc _; simp [joinAllCost]
  | cons a as ih =>
    intro acc hacc
    have h1 : joinStepCost acc (opts a) ≤ stepBound N := by
      have hmul := Nat.mul_le_mul hacc (hopts a)
      simp only [joinStepCost, stepBound]
      exact Nat.add_le_add hmul (Nat.mul_le_mul hmul hmul)
    have h2 := ih (joinStep states acc (opts a)) (le_trans joinStep_length_le hN)
    rw [joinAllCost]
    calc joinStepCost acc (opts a) +
          joinAllCost states opts as (joinStep states acc (opts a))
        ≤ stepBound N + as.length * stepBound N := Nat.add_le_add h1 h2
      _ = (as.length + 1) * stepBound N := by rw [Nat.succ_mul]; omega
      _ = (a :: as).length * stepBound N := by simp

theorem layer_entry_length_le {states : List S} {A : Automaton S Γ} {tab : Table S}
    {γ : Γ} (q : S) :
    (tableLookup (layer states A tab γ) q).length ≤ 2 ^ states.length := by
  by_cases hq : q ∈ states
  · rw [layer, tableLookup_map hq]
    refine length_le_two_pow (List.nodup_dedup _) fun T hT => ?_
    rw [List.mem_dedup, List.mem_flatMap] at hT
    obtain ⟨e, -, hT⟩ := hT
    exact joinAll_canonical _ _ joinStart_canonical T hT
  · rw [layer, tableLookup_eq_nil_of_not_mem hq]
    simp

/-- **The layer cost, in closed form.** -/
theorem layerCost_le {states : List S} {A : Automaton S Γ} {tab : Table S} {γ : Γ}
    {N D : Nat} (hN : 2 ^ states.length ≤ N)
    (htab : ∀ q, (tableLookup tab q).length ≤ N)
    (hdeg : ∀ e ∈ A.edges, e.targets.length ≤ D) :
    layerCost states A tab γ ≤
      states.length * (A.edges.length * (D * stepBound N) + N * N) := by
  rw [layerCost]
  refine sum_map_le fun q _ => Nat.add_le_add ?_ ?_
  · refine le_trans (sum_map_le fun e he => ?_)
      (Nat.mul_le_mul_right _ (List.length_filter_le _ _))
    exact le_trans
      (joinAllCost_le hN htab e.targets (joinStart states)
        (le_trans joinStart_length_le hN))
      (Nat.mul_le_mul_right _ (hdeg e (mem_edgesFrom_iff.1 he).1))
  · exact Nat.mul_le_mul (le_trans (layer_entry_length_le q) hN)
      (le_trans (layer_entry_length_le q) hN)

/-- **The cost of the whole dynamic program, in closed form**: one bounded layer per letter
of the word. -/
theorem leadTableCost_le {states : List S} {A : Automaton S Γ} {N D : Nat}
    (hN : 2 ^ states.length ≤ N) (hdeg : ∀ e ∈ A.edges, e.targets.length ≤ D) :
    ∀ w : List Γ, leadTableCost states A w ≤
      w.length * (states.length * (A.edges.length * (D * stepBound N) + N * N)) := by
  intro w
  induction w with
  | nil => simp [leadTableCost]
  | cons γ w ih =>
    rw [leadTableCost]
    have h1 : layerCost states A (leadTable states A w) γ ≤
        states.length * (A.edges.length * (D * stepBound N) + N * N) :=
      layerCost_le hN (fun q => le_trans (leadSetsDp_length_le w q) hN) hdeg
    calc layerCost states A (leadTable states A w) γ + leadTableCost states A w
        ≤ states.length * (A.edges.length * (D * stepBound N) + N * N) +
            w.length * (states.length * (A.edges.length * (D * stepBound N) + N * N)) :=
          Nat.add_le_add h1 ih
      _ = (w.length + 1) *
            (states.length * (A.edges.length * (D * stepBound N) + N * N)) := by
          rw [Nat.succ_mul]; omega
      _ = (γ :: w).length *
            (states.length * (A.edges.length * (D * stepBound N) + N * N)) := by simp

end Cost

/-! ## The optimized saturation round

The same incremental fold over a rule's targets, each against the dynamic program for its
own replacement word. The characterization is **literally the one**
`Saturation.mem_satCandidates_iff` gives, so the optimized round proposes the same edges as
the original and everything proved about the original transfers. The original enumeration is
not called. -/

section Round

variable {P X : Type u} [DecidableEq P] [DecidableEq X] [DecidableEq Γ]

theorem mem_satCandidatesDp_iff {states : List (P ⊕ X)} {s : System P Γ}
    {A : Automaton (P ⊕ X) Γ}
    (hstates : ∀ e ∈ A.edges, ∀ q ∈ e.targets, q ∈ states)
    (hroots : ∀ r ∈ s.rules, ∀ tg ∈ r.targets, (Sum.inl tg.location : P ⊕ X) ∈ states)
    {e : Edge (P ⊕ X) Γ} :
    e ∈ satCandidatesDp states s A ↔
      ∃ r ∈ s.rules, ∃ parts,
        List.Forall₂ (fun tg T => A.Leads (Sum.inl (Target.location tg))
          (Target.push tg) T) r.targets parts ∧
        e = ⟨Sum.inl r.source, r.pop, canon states parts.flatten⟩ := by
  rw [satCandidatesDp]
  simp only [List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨r, hr, T, hT, rfl⟩
    obtain ⟨a0, ha0, parts, hparts, rfl⟩ :=
      (mem_joinAll_iff
        (R := fun tg T' => A.Leads (Sum.inl (Target.location tg)) (Target.push tg) T')
        r.targets (joinStart states)
        (fun tg htg T' => mem_leadSetsDp_iff hstates _ _ (hroots r hr tg htg) T')
        joinStart_canonical T).1 hT
    refine ⟨r, hr, parts, hparts, ?_⟩
    rw [show a0 = ([] : List (P ⊕ X)) from by simpa [joinStart, canon_nil] using ha0]
    simp
  · rintro ⟨r, hr, parts, hparts, rfl⟩
    refine ⟨r, hr, canon states parts.flatten, ?_, rfl⟩
    refine (mem_joinAll_iff
      (R := fun tg T' => A.Leads (Sum.inl (Target.location tg)) (Target.push tg) T')
      r.targets (joinStart states)
      (fun tg htg T' => mem_leadSetsDp_iff hstates _ _ (hroots r hr tg htg) T')
      joinStart_canonical _).2 ⟨canon states [], by simp [joinStart], parts, hparts, ?_⟩
    rw [canon_nil]
    simp

/-- **The optimized round proposes exactly the original's edges.** -/
theorem mem_satCandidatesDp_iff_mem_satCandidates {states : List (P ⊕ X)}
    {s : System P Γ} {A : Automaton (P ⊕ X) Γ}
    (hstates : ∀ e ∈ A.edges, ∀ q ∈ e.targets, q ∈ states)
    (hroots : ∀ r ∈ s.rules, ∀ tg ∈ r.targets, (Sum.inl tg.location : P ⊕ X) ∈ states)
    {e : Edge (P ⊕ X) Γ} :
    e ∈ satCandidatesDp states s A ↔ e ∈ satCandidates states s A :=
  (mem_satCandidatesDp_iff hstates hroots).trans
    Saturation.mem_satCandidates_iff.symm

/-- **The optimized round is the original round**, edge for edge up to membership. -/
theorem mem_satStepDp_iff {states : List (P ⊕ X)} {s : System P Γ}
    {A : Automaton (P ⊕ X) Γ}
    (hstates : ∀ e ∈ A.edges, ∀ q ∈ e.targets, q ∈ states)
    (hroots : ∀ r ∈ s.rules, ∀ tg ∈ r.targets, (Sum.inl tg.location : P ⊕ X) ∈ states)
    {e : Edge (P ⊕ X) Γ} :
    e ∈ (satStepDp states s A).edges ↔ e ∈ (satStep states s A).edges := by
  rw [satStepDp, satStep]
  simp only [List.mem_union_iff]
  rw [mem_satCandidatesDp_iff_mem_satCandidates hstates hroots]

theorem final_satStepDp {states : List (P ⊕ X)} {s : System P Γ}
    {A : Automaton (P ⊕ X) Γ} : (satStepDp states s A).final = A.final := rfl

end Round

end Silmaril.Proofs.Computability.Pds.Obligation
