module

public import Silmaril.Computability.Pds.Solver.Defs
public import Silmaril.Proofs.Computability.Pds.Obligation

public section

namespace Silmaril.Proofs.Computability.Pds.Solver

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Saturation
open Silmaril.Computability.Pds.Obligation
open Silmaril.Computability.Pds.Solver

universe u v

variable {S : Type u} {Γ : Type v}

/-! ## Congruence in the edge set

Everything the solver computes depends on the automaton only through **which edges and
final states it has**, never through the order of the lists. These two lemmas are what let
the optimized round, which builds its candidate list in a different order, stand in for the
specification round. -/

/-- `Leads` depends only on edge membership. -/
theorem leads_congr {A B : Automaton S Γ} (h : ∀ e, e ∈ A.edges ↔ e ∈ B.edges) :
    ∀ (w : List Γ) (q : S) (T : List S), A.Leads q w T ↔ B.Leads q w T := by
  intro w
  induction w with
  | nil =>
    intro q T
    rw [Saturation.leads_nil_iff, Saturation.leads_nil_iff]
  | cons γ w ih =>
    intro q T
    rw [Obligation.leads_cons_iff, Obligation.leads_cons_iff]
    constructor
    · rintro ⟨e, he, hsource, hletter, parts, hparts, rfl⟩
      exact ⟨e, (h e).1 he, hsource, hletter, parts,
        Saturation.leadsEach_iff_forall₂.2
          ((Saturation.leadsEach_iff_forall₂.1 hparts).imp fun a b hab =>
            (ih a b).1 hab), rfl⟩
    · rintro ⟨e, he, hsource, hletter, parts, hparts, rfl⟩
      exact ⟨e, (h e).2 he, hsource, hletter, parts,
        Saturation.leadsEach_iff_forall₂.2
          ((Saturation.leadsEach_iff_forall₂.1 hparts).imp fun a b hab =>
            (ih a b).2 hab), rfl⟩

/-- Acceptance depends only on edge and final-state membership. -/
theorem accepts_congr {A B : Automaton S Γ} (hedges : ∀ e, e ∈ A.edges ↔ e ∈ B.edges)
    (hfinal : ∀ q, q ∈ A.final ↔ q ∈ B.final) {q : S} {w : List Γ} :
    A.Accepts q w ↔ B.Accepts q w :=
  ⟨Saturation.accepts_mono (fun e he => (hedges e).1 he) fun x hx => (hfinal x).1 hx,
    Saturation.accepts_mono (fun e he => (hedges e).2 he) fun x hx => (hfinal x).2 hx⟩

/-! ## Acceptance, one Boolean per state per suffix -/

section Accept

variable [DecidableEq S] [DecidableEq Γ]

theorem boolLookup_map {states : List S} {f : S → Bool} {q : S} (hq : q ∈ states) :
    boolLookup (states.map fun x => (x, f x)) q = f q := by
  induction states with
  | nil => simp at hq
  | cons p states ih =>
    rcases List.mem_cons.1 hq with rfl | hq
    · simp [boolLookup]
    · rw [List.map_cons, boolLookup]
      by_cases hpq : p = q
      · subst hpq
        simp
      · simp only [hpq, ite_false]
        exact ih hq

/-- **The tabulated check decides acceptance.** One Boolean per state per suffix, each layer
read off the previous one, with no recursion into the obligations. The hypothesis is the
standing covering invariant: every obligation lies in the state list. -/
theorem acceptsCheckDp_eq_true_iff {states : List S} {A : Automaton S Γ}
    (hstates : ∀ e ∈ A.edges, ∀ q ∈ e.targets, q ∈ states) :
    ∀ (w : List Γ) (q : S), q ∈ states →
      (acceptsCheckDp states A q w = true ↔ A.Accepts q w) := by
  intro w
  induction w with
  | nil =>
    intro q hq
    rw [acceptsCheckDp, acceptTable, acceptBase, boolLookup_map hq,
      Saturation.accepts_nil_iff]
    simp
  | cons γ w ih =>
    intro q hq
    rw [acceptsCheckDp, acceptTable, acceptLayer, boolLookup_map hq,
      Saturation.accepts_cons_iff]
    simp only [List.any_eq_true, List.all_eq_true]
    constructor
    · rintro ⟨e, he, hall⟩
      obtain ⟨hemem, hsource, hletter⟩ := Obligation.mem_edgesFrom_iff.1 he
      refine ⟨e, hemem, hsource, hletter, fun t ht => ?_⟩
      exact (ih t (hstates e hemem t ht)).1 (by simpa [acceptsCheckDp] using hall t ht)
    · rintro ⟨e, hemem, hsource, hletter, hall⟩
      refine ⟨e, Obligation.mem_edgesFrom_iff.2 ⟨hemem, hsource, hletter⟩, fun t ht => ?_⟩
      have := (ih t (hstates e hemem t ht)).2 (hall t ht)
      simpa [acceptsCheckDp] using this

/-- **The tabulated check agrees with the specification check**, Boolean for Boolean. -/
theorem acceptsCheckDp_eq_acceptsCheck {states : List S} {A : Automaton S Γ}
    (hstates : ∀ e ∈ A.edges, ∀ q ∈ e.targets, q ∈ states) (w : List Γ) (q : S)
    (hq : q ∈ states) : acceptsCheckDp states A q w = acceptsCheck A q w := by
  rw [Bool.eq_iff_iff, acceptsCheckDp_eq_true_iff hstates w q hq,
    Saturation.acceptsCheck_eq_true_iff w q]

end Accept

/-! ## The optimized rounds -/

variable {P : Type u} {X : Type u}

section Rounds

variable [DecidableEq P] [DecidableEq X] [DecidableEq Γ]

/-! ### One round -/

theorem edges_subset_satStepDp {states : List (P ⊕ X)} {s : System P Γ}
    {A : Automaton (P ⊕ X) Γ} : ∀ e ∈ A.edges, e ∈ (satStepDp states s A).edges :=
  fun _ he => List.mem_union_iff.2 (Or.inr he)

theorem satStepDp_nodup {states : List (P ⊕ X)} {s : System P Γ}
    {A : Automaton (P ⊕ X) Γ} (h : A.edges.Nodup) : (satStepDp states s A).edges.Nodup :=
  List.Nodup.union _ h

theorem ruleSets_canonical {states : List (P ⊕ X)} {A : Automaton (P ⊕ X) Γ}
    {r : Rule P Γ} : ∀ T ∈ ruleSets states A r, T = canon states T :=
  fun T hT => Obligation.joinAll_canonical _ _ Obligation.joinStart_canonical T hT

theorem satCandidatesDp_subset_candidateEdges {states : List (P ⊕ X)} {letters : List Γ}
    {s : System P Γ} {A : Automaton (P ⊕ X) Γ}
    (hsource : ∀ r ∈ s.rules, (Sum.inl r.source : P ⊕ X) ∈ states)
    (hpop : ∀ r ∈ s.rules, r.pop ∈ letters) :
    ∀ e ∈ satCandidatesDp states s A, e ∈ candidateEdges states letters := by
  intro e he
  rw [satCandidatesDp] at he
  simp only [List.mem_flatMap, List.mem_map] at he
  obtain ⟨r, hr, T, hT, rfl⟩ := he
  refine Saturation.mem_candidateEdges (hsource r hr) (hpop r hr) ?_
  show List.Sublist T states
  rw [ruleSets_canonical T hT]
  exact Saturation.canon_sublist

theorem satStepDp_subset_candidateEdges {states : List (P ⊕ X)} {letters : List Γ}
    {s : System P Γ} {A : Automaton (P ⊕ X) Γ}
    (hA : ∀ e ∈ A.edges, e ∈ candidateEdges states letters)
    (hsource : ∀ r ∈ s.rules, (Sum.inl r.source : P ⊕ X) ∈ states)
    (hpop : ∀ r ∈ s.rules, r.pop ∈ letters) :
    ∀ e ∈ (satStepDp states s A).edges, e ∈ candidateEdges states letters := by
  intro e he
  rcases List.mem_union_iff.1 he with he | he
  · exact satCandidatesDp_subset_candidateEdges hsource hpop e he
  · exact hA e he

/-- **The specification round depends only on edge membership.** -/
theorem mem_satStep_congr {states : List (P ⊕ X)} {s : System P Γ}
    {A B : Automaton (P ⊕ X) Γ} (hAB : ∀ e, e ∈ A.edges ↔ e ∈ B.edges)
    (e : Edge (P ⊕ X) Γ) :
    e ∈ (satStep states s A).edges ↔ e ∈ (satStep states s B).edges := by
  simp only [satStep, List.mem_union_iff, Saturation.mem_satCandidates_iff]
  constructor
  · rintro (⟨r, hr, parts, hparts, rfl⟩ | he)
    · exact Or.inl ⟨r, hr, parts,
        hparts.imp (fun _ _ hab => (leads_congr hAB _ _ _).1 hab), rfl⟩
    · exact Or.inr ((hAB e).1 he)
  · rintro (⟨r, hr, parts, hparts, rfl⟩ | he)
    · exact Or.inl ⟨r, hr, parts,
        hparts.imp (fun _ _ hab => (leads_congr hAB _ _ _).2 hab), rfl⟩
    · exact Or.inr ((hAB e).2 he)

theorem mem_saturate_congr {states : List (P ⊕ X)} {s : System P Γ}
    {A B : Automaton (P ⊕ X) Γ} (hAB : ∀ e, e ∈ A.edges ↔ e ∈ B.edges) :
    ∀ (n : Nat) (e : Edge (P ⊕ X) Γ),
      e ∈ (saturate states s A n).edges ↔ e ∈ (saturate states s B n).edges := by
  intro n
  induction n with
  | zero => exact fun e => hAB e
  | succ n ih => exact fun e => mem_satStep_congr ih e

/-- Iterating from one round is the same as one more round. -/
theorem saturate_satStep {states : List (P ⊕ X)} {s : System P Γ}
    {A : Automaton (P ⊕ X) Γ} :
    ∀ n : Nat, saturate states s (satStep states s A) n = saturate states s A (n + 1) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [saturate, ih]; rfl

/-! ### Iterating the optimized round -/

theorem final_saturateDp {states : List (P ⊕ X)} {s : System P Γ}
    {A : Automaton (P ⊕ X) Γ} : ∀ n, (saturateDp states s A n).final = A.final := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [saturateDp, Obligation.final_satStepDp, ih]

theorem edges_subset_saturateDp {states : List (P ⊕ X)} {s : System P Γ}
    {A : Automaton (P ⊕ X) Γ} :
    ∀ (n : Nat), ∀ e ∈ A.edges, e ∈ (saturateDp states s A n).edges := by
  intro n
  induction n with
  | zero => exact fun _ he => he
  | succ n ih => exact fun e he => edges_subset_satStepDp e (ih e he)

theorem saturateDp_nodup {states : List (P ⊕ X)} {s : System P Γ}
    {A : Automaton (P ⊕ X) Γ} (h : A.edges.Nodup) :
    ∀ n, (saturateDp states s A n).edges.Nodup := by
  intro n
  induction n with
  | zero => exact h
  | succ n ih => exact satStepDp_nodup ih

theorem saturateDp_subset_candidateEdges {states : List (P ⊕ X)} {letters : List Γ}
    {s : System P Γ} {A : Automaton (P ⊕ X) Γ}
    (hA : ∀ e ∈ A.edges, e ∈ candidateEdges states letters)
    (hsource : ∀ r ∈ s.rules, (Sum.inl r.source : P ⊕ X) ∈ states)
    (hpop : ∀ r ∈ s.rules, r.pop ∈ letters) :
    ∀ n, ∀ e ∈ (saturateDp states s A n).edges, e ∈ candidateEdges states letters := by
  intro n
  induction n with
  | zero => exact hA
  | succ n ih => exact satStepDp_subset_candidateEdges ih hsource hpop

/-- **The covering invariant is preserved by the optimized rounds**: every obligation of
every edge stays in the state list, which is what the dynamic program's semantics needs. -/
theorem targets_states_saturateDp {states : List (P ⊕ X)} {letters : List Γ}
    {s : System P Γ} {A : Automaton (P ⊕ X) Γ}
    (hA : ∀ e ∈ A.edges, e ∈ candidateEdges states letters)
    (hsource : ∀ r ∈ s.rules, (Sum.inl r.source : P ⊕ X) ∈ states)
    (hpop : ∀ r ∈ s.rules, r.pop ∈ letters) (n : Nat) :
    ∀ e ∈ (saturateDp states s A n).edges, ∀ q ∈ e.targets, q ∈ states := fun e he =>
  Saturation.targets_subset_of_mem_candidateEdges
    (saturateDp_subset_candidateEdges (letters := letters) hA hsource hpop n e he)

/-- **The optimized rounds compute the specification's rounds**, up to edge membership. List
order is not claimed: the optimized round builds its candidates in another order. -/
theorem mem_saturateDp_iff {states : List (P ⊕ X)} {letters : List Γ} {s : System P Γ}
    {A : Automaton (P ⊕ X) Γ}
    (hA : ∀ e ∈ A.edges, e ∈ candidateEdges states letters)
    (hsource : ∀ r ∈ s.rules, (Sum.inl r.source : P ⊕ X) ∈ states)
    (hpop : ∀ r ∈ s.rules, r.pop ∈ letters)
    (hroots : ∀ r ∈ s.rules, ∀ tg ∈ r.targets, (Sum.inl tg.location : P ⊕ X) ∈ states) :
    ∀ (n : Nat) (e : Edge (P ⊕ X) Γ),
      e ∈ (saturateDp states s A n).edges ↔ e ∈ (saturate states s A n).edges := by
  intro n
  induction n with
  | zero => exact fun _ => Iff.rfl
  | succ n ih =>
    intro e
    rw [saturateDp, saturate,
      Obligation.mem_satStepDp_iff
        (targets_states_saturateDp (letters := letters) hA hsource hpop n) hroots]
    exact mem_satStep_congr ih e

/-! ### The early-stop loop -/

theorem satStableDp_eq_true_iff {states : List (P ⊕ X)} {s : System P Γ}
    {A : Automaton (P ⊕ X) Γ} :
    satStableDp states s A = true ↔ ∀ e ∈ (satStepDp states s A).edges, e ∈ A.edges := by
  simp [satStableDp, EdgesCovered, List.all_eq_true]

theorem saturateFix_succ {states : List (P ⊕ X)} {s : System P Γ}
    {A : Automaton (P ⊕ X) Γ} {n : Nat} :
    saturateFix states s A (n + 1) =
      if satStableDp states s A then A
      else saturateFix states s (satStepDp states s A) n := rfl

theorem final_saturateFix {states : List (P ⊕ X)} {s : System P Γ} :
    ∀ (n : Nat) (A : Automaton (P ⊕ X) Γ), (saturateFix states s A n).final = A.final := by
  intro n
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih =>
    intro A
    rw [saturateFix_succ]
    by_cases hst : satStableDp states s A = true
    · simp only [hst, ite_true]
    · simp only [Bool.not_eq_true] at hst
      simp only [hst, Bool.false_eq_true, ite_false]
      rw [ih, Obligation.final_satStepDp]

/-- **The early-stop loop's output is one of the specification's rounds**, up to edge
membership, at a round number within the fuel. This is what carries the solver's soundness —
which is a statement about automata reached by rounds from the input one — to the loop. -/
theorem exists_mem_saturateFix_iff {states : List (P ⊕ X)} {letters : List Γ}
    {s : System P Γ}
    (hsource : ∀ r ∈ s.rules, (Sum.inl r.source : P ⊕ X) ∈ states)
    (hpop : ∀ r ∈ s.rules, r.pop ∈ letters)
    (hroots : ∀ r ∈ s.rules, ∀ tg ∈ r.targets, (Sum.inl tg.location : P ⊕ X) ∈ states) :
    ∀ (n : Nat) (A : Automaton (P ⊕ X) Γ),
      (∀ e ∈ A.edges, e ∈ candidateEdges states letters) →
      ∃ k ≤ n, ∀ e : Edge (P ⊕ X) Γ,
        e ∈ (saturateFix states s A n).edges ↔ e ∈ (saturate states s A k).edges := by
  intro n
  induction n with
  | zero => exact fun A _ => ⟨0, le_rfl, fun _ => Iff.rfl⟩
  | succ n ih =>
    intro A hA
    rw [saturateFix_succ]
    by_cases hst : satStableDp states s A = true
    · simp only [hst, ite_true]
      exact ⟨0, Nat.zero_le _, fun _ => Iff.rfl⟩
    · simp only [Bool.not_eq_true] at hst
      simp only [hst, Bool.false_eq_true, ite_false]
      obtain ⟨k, hk, hiff⟩ := ih (satStepDp states s A)
        (satStepDp_subset_candidateEdges hA hsource hpop)
      refine ⟨k + 1, by omega, fun e => ?_⟩
      rw [hiff e]
      have hstep : ∀ e' : Edge (P ⊕ X) Γ,
          e' ∈ (satStepDp states s A).edges ↔ e' ∈ (satStep states s A).edges := fun e' =>
        Obligation.mem_satStepDp_iff
          (fun e'' he'' => Saturation.targets_subset_of_mem_candidateEdges (hA e'' he''))
          hroots
      rw [mem_saturate_congr hstep k e, saturate_satStep k]

/-- Either the loop has stopped, or every one of its steps has added an edge — and the edge
lists are deduplicated candidates, so the second cannot happen beyond the candidate count. -/
theorem satStableDp_saturateFix_or {states : List (P ⊕ X)} {letters : List Γ}
    {s : System P Γ}
    (hsource : ∀ r ∈ s.rules, (Sum.inl r.source : P ⊕ X) ∈ states)
    (hpop : ∀ r ∈ s.rules, r.pop ∈ letters) :
    ∀ (n : Nat) (A : Automaton (P ⊕ X) Γ), A.edges.Nodup →
      (∀ e ∈ A.edges, e ∈ candidateEdges states letters) →
      satStableDp states s (saturateFix states s A n) = true ∨
        A.edges.length + n ≤ states.length * (letters.length * 2 ^ states.length) := by
  intro n
  induction n with
  | zero =>
    intro A hnodup hA
    exact Or.inr (by simpa using Saturation.length_edges_le hnodup hA)
  | succ n ih =>
    intro A hnodup hA
    rw [saturateFix_succ]
    by_cases hst : satStableDp states s A = true
    · simp only [hst, ite_true]
      exact Or.inl trivial
    · simp only [Bool.not_eq_true] at hst
      simp only [hst, Bool.false_eq_true, ite_false]
      obtain ⟨e, he, he'⟩ : ∃ e ∈ (satStepDp states s A).edges, e ∉ A.edges := by
        by_contra hcon
        rw [satStableDp_eq_true_iff.2 (by simpa using hcon)] at hst
        exact Bool.noConfusion hst
      have hlt : A.edges.length < (satStepDp states s A).edges.length :=
        Saturation.length_lt_of_mem_not_mem hnodup he he'
      rcases ih (satStepDp states s A) (satStepDp_nodup hnodup)
        (satStepDp_subset_candidateEdges hA hsource hpop) with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)

/-- **The fuel `fixFuel` always suffices.** The loop's output is stable at it, so the
correctness statement at that fuel needs no stability witness. The fuel is astronomically
large, but the loop stops at the first round that adds nothing, so it is a bound on the
iterations the loop may take and not a number of rounds it runs. -/
theorem satStableDp_saturateFix_fixFuel {states : List (P ⊕ X)} {letters : List Γ}
    {s : System P Γ} {A : Automaton (P ⊕ X) Γ} (hnodup : A.edges.Nodup)
    (hA : ∀ e ∈ A.edges, e ∈ candidateEdges states letters)
    (hsource : ∀ r ∈ s.rules, (Sum.inl r.source : P ⊕ X) ∈ states)
    (hpop : ∀ r ∈ s.rules, r.pop ∈ letters) :
    satStableDp states s (saturateFix states s A (fixFuel states letters)) = true := by
  rcases satStableDp_saturateFix_or (letters := letters) hsource hpop
    (fixFuel states letters) A hnodup hA with h | h
  · exact h
  · simp only [fixFuel] at h
    omega

end Rounds

/-! ## The decision procedure on the optimized path

The solver's soundness is a statement about automata reached by **rounds** from the input
automaton, so it cannot be applied to an arbitrary stable automaton: stability does not
exclude a spurious edge. Both results below therefore go through the membership-level
identification with a specification round, and then through the relativized
`Saturation.reaches_iff_acceptsCheck_dom_of_stable`. -/

section Decision

variable [DecidableEq P] [DecidableEq X] [DecidableEq Γ]

/-- **Reachability is decided by the optimized rounds and the tabulated check**, under the
relativized hypotheses of the solver and a stability check on the optimized round. -/
theorem reaches_iff_acceptsCheckDp_dom_of_stable {states : List (P ⊕ X)} {letters : List Γ}
    {s : System P Γ} {tgt : Config P Γ → Prop} {A₀ : Automaton (P ⊕ X) Γ}
    {Dom : (P ⊕ X) → Prop} (hroot : NoRootTargets A₀)
    (hdenote : ∀ p : P, Dom (Sum.inl p) → ∀ β, A₀.Accepts (Sum.inl p) β → tgt ⟨p, β⟩)
    (hdenote' : ∀ c, Dom (Sum.inl c.location) → tgt c → configSet A₀ c)
    (hsrc : ∀ e ∈ A₀.edges, Dom e.source) (hfin : ∀ q ∈ A₀.final, Dom q)
    (hA : ∀ e ∈ A₀.edges, e ∈ candidateEdges states letters)
    (hsource : ∀ r ∈ s.rules, (Sum.inl r.source : P ⊕ X) ∈ states)
    (hpop : ∀ r ∈ s.rules, r.pop ∈ letters)
    (hroots : ∀ r ∈ s.rules, ∀ tg ∈ r.targets, (Sum.inl tg.location : P ⊕ X) ∈ states)
    (hdomRule : ∀ r ∈ s.rules, ∀ tg ∈ r.targets, Dom (Sum.inl (Target.location tg)))
    {n : Nat} (hstable : satStableDp states s (saturateDp states s A₀ n) = true)
    {c : Config P Γ} (hc : Dom (Sum.inl c.location))
    (hcs : (Sum.inl c.location : P ⊕ X) ∈ states) :
    acceptsCheckDp states (saturateDp states s A₀ n) (Sum.inl c.location) c.stack = true ↔
      s.Reaches tgt c := by
  have hiff := mem_saturateDp_iff (letters := letters) hA hsource hpop hroots n
  have hinv := targets_states_saturateDp (letters := letters) hA hsource hpop n
  have hfinal : ∀ q, q ∈ (saturateDp states s A₀ n).final ↔
      q ∈ (saturate states s A₀ n).final := by
    intro q
    rw [final_saturateDp n, Saturation.final_saturate n]
  have hstable' : ∀ e ∈ (satStep states s (saturate states s A₀ n)).edges,
      e ∈ (saturate states s A₀ n).edges := by
    intro e he
    refine (hiff e).1 (satStableDp_eq_true_iff.1 hstable e ?_)
    rw [Obligation.mem_satStepDp_iff hinv hroots]
    exact (mem_satStep_congr hiff e).2 he
  refine ((acceptsCheckDp_eq_true_iff hinv c.stack _ hcs).trans
    ((accepts_congr hiff hfinal (B := saturate states s A₀ n)).trans ?_))
  exact (Saturation.acceptsCheck_eq_true_iff c.stack (Sum.inl c.location)).symm.trans
    (Saturation.reaches_iff_acceptsCheck_dom_of_stable (letters := letters) hroot hdenote
      hdenote' hsrc hfin hA hsource hpop hroots hdomRule hstable' hc)

/-- **Reachability is decided by the early-stop loop and the tabulated check.** The
stability check is the loop's own, so for a concrete system `decide` discharges it; and
`satStableDp_saturateFix_fixFuel` discharges it outright at `fixFuel`. -/
theorem reaches_iff_acceptsCheckDp_fix_dom {states : List (P ⊕ X)} {letters : List Γ}
    {s : System P Γ} {tgt : Config P Γ → Prop} {A₀ : Automaton (P ⊕ X) Γ}
    {Dom : (P ⊕ X) → Prop} (hroot : NoRootTargets A₀)
    (hdenote : ∀ p : P, Dom (Sum.inl p) → ∀ β, A₀.Accepts (Sum.inl p) β → tgt ⟨p, β⟩)
    (hdenote' : ∀ c, Dom (Sum.inl c.location) → tgt c → configSet A₀ c)
    (hsrc : ∀ e ∈ A₀.edges, Dom e.source) (hfin : ∀ q ∈ A₀.final, Dom q)
    (hA : ∀ e ∈ A₀.edges, e ∈ candidateEdges states letters)
    (hsource : ∀ r ∈ s.rules, (Sum.inl r.source : P ⊕ X) ∈ states)
    (hpop : ∀ r ∈ s.rules, r.pop ∈ letters)
    (hroots : ∀ r ∈ s.rules, ∀ tg ∈ r.targets, (Sum.inl tg.location : P ⊕ X) ∈ states)
    (hdomRule : ∀ r ∈ s.rules, ∀ tg ∈ r.targets, Dom (Sum.inl (Target.location tg)))
    {fuel : Nat}
    (hstable : satStableDp states s (saturateFix states s A₀ fuel) = true)
    {c : Config P Γ} (hc : Dom (Sum.inl c.location))
    (hcs : (Sum.inl c.location : P ⊕ X) ∈ states) :
    acceptsCheckDp states (saturateFix states s A₀ fuel) (Sum.inl c.location) c.stack
        = true ↔
      s.Reaches tgt c := by
  obtain ⟨k, -, hiff⟩ :=
    exists_mem_saturateFix_iff (letters := letters) hsource hpop hroots fuel A₀ hA
  have hcand : ∀ e ∈ (saturateFix states s A₀ fuel).edges,
      e ∈ candidateEdges states letters := fun e he =>
    Saturation.saturate_subset_candidateEdges hA hsource hpop k e ((hiff e).1 he)
  have hinv : ∀ e ∈ (saturateFix states s A₀ fuel).edges, ∀ q ∈ e.targets, q ∈ states :=
    fun e he => Saturation.targets_subset_of_mem_candidateEdges (hcand e he)
  have hfinal : ∀ q, q ∈ (saturateFix states s A₀ fuel).final ↔
      q ∈ (saturate states s A₀ k).final := by
    intro q
    rw [final_saturateFix fuel A₀, Saturation.final_saturate k]
  have hstable' : ∀ e ∈ (satStep states s (saturate states s A₀ k)).edges,
      e ∈ (saturate states s A₀ k).edges := by
    intro e he
    refine (hiff e).1 (satStableDp_eq_true_iff.1 hstable e ?_)
    rw [Obligation.mem_satStepDp_iff hinv hroots]
    exact (mem_satStep_congr hiff e).2 he
  refine ((acceptsCheckDp_eq_true_iff hinv c.stack _ hcs).trans
    ((accepts_congr hiff hfinal (B := saturate states s A₀ k)).trans ?_))
  exact (Saturation.acceptsCheck_eq_true_iff c.stack (Sum.inl c.location)).symm.trans
    (Saturation.reaches_iff_acceptsCheck_dom_of_stable (letters := letters) hroot hdenote
      hdenote' hsrc hfin hA hsource hpop hroots hdomRule hstable' hc)

/-- **The same with no stability witness, at the fuel that always suffices.** -/
theorem reaches_iff_acceptsCheckDp_fix_dom_of_fixFuel {states : List (P ⊕ X)}
    {letters : List Γ} {s : System P Γ} {tgt : Config P Γ → Prop}
    {A₀ : Automaton (P ⊕ X) Γ} {Dom : (P ⊕ X) → Prop} (hnodup : A₀.edges.Nodup)
    (hroot : NoRootTargets A₀)
    (hdenote : ∀ p : P, Dom (Sum.inl p) → ∀ β, A₀.Accepts (Sum.inl p) β → tgt ⟨p, β⟩)
    (hdenote' : ∀ c, Dom (Sum.inl c.location) → tgt c → configSet A₀ c)
    (hsrc : ∀ e ∈ A₀.edges, Dom e.source) (hfin : ∀ q ∈ A₀.final, Dom q)
    (hA : ∀ e ∈ A₀.edges, e ∈ candidateEdges states letters)
    (hsource : ∀ r ∈ s.rules, (Sum.inl r.source : P ⊕ X) ∈ states)
    (hpop : ∀ r ∈ s.rules, r.pop ∈ letters)
    (hroots : ∀ r ∈ s.rules, ∀ tg ∈ r.targets, (Sum.inl tg.location : P ⊕ X) ∈ states)
    (hdomRule : ∀ r ∈ s.rules, ∀ tg ∈ r.targets, Dom (Sum.inl (Target.location tg)))
    {c : Config P Γ} (hc : Dom (Sum.inl c.location))
    (hcs : (Sum.inl c.location : P ⊕ X) ∈ states) :
    acceptsCheckDp states (saturateFix states s A₀ (fixFuel states letters))
        (Sum.inl c.location) c.stack = true ↔
      s.Reaches tgt c :=
  reaches_iff_acceptsCheckDp_fix_dom (letters := letters) hroot hdenote hdenote' hsrc hfin
    hA hsource hpop hroots hdomRule
    (satStableDp_saturateFix_fixFuel (letters := letters) hnodup hA hsource hpop) hc hcs

end Decision

end Silmaril.Proofs.Computability.Pds.Solver
