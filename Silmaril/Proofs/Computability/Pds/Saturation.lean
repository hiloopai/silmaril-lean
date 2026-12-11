module

public import Silmaril.Computability.Pds.Saturation.Defs
public import Silmaril.Proofs.Computability.Pds.Reachability

public section

namespace Silmaril.Proofs.Computability.Pds.Saturation

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Saturation

universe u v

variable {S : Type u} {Γ : Type v}

/-! ## A list fact -/

theorem forall₂_exists_of_mem {α β : Type*} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) {x : α} (hx : x ∈ l₁) : ∃ y ∈ l₂, R x y := by
  induction h with
  | nil => simp at hx
  | cons hr _ ih =>
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨_, by simp, hr⟩
    · obtain ⟨y, hy, hR⟩ := ih hx
      exact ⟨y, List.mem_cons_of_mem _ hy, hR⟩

theorem forall₂_flip {α β : Type*} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) : List.Forall₂ (fun b a => R a b) l₂ l₁ := by
  induction h with
  | nil => exact .nil
  | cons h1 _ ih => exact .cons h1 ih

/-! ## Obligation sets -/

theorem acceptsAll_congr {A : Automaton S Γ} {T T' : List S} {w : List Γ}
    (h : ∀ q, q ∈ T ↔ q ∈ T') : A.AcceptsAll T w ↔ A.AcceptsAll T' w := by
  simp only [Automaton.AcceptsAll]
  exact ⟨fun hT q hq => hT q ((h q).2 hq), fun hT q hq => hT q ((h q).1 hq)⟩

theorem acceptsAll_flatten_iff {A : Automaton S Γ} {parts : List (List S)} {w : List Γ} :
    A.AcceptsAll parts.flatten w ↔ ∀ T ∈ parts, A.AcceptsAll T w := by
  simp only [Automaton.AcceptsAll, List.mem_flatten]
  exact ⟨fun h T hT q hq => h q ⟨T, hT, hq⟩, fun h q ⟨T, hT, hq⟩ => h T hT q hq⟩

/-- An edge with an empty obligation set accepts whatever follows it. -/
theorem accepts_of_targets_nil {A : Automaton S Γ} {q : S} {γ : Γ} {w : List Γ}
    {e : Edge S Γ} (he : e ∈ A.edges) (hsource : e.source = q) (hletter : e.letter = γ)
    (hnil : e.targets = []) : A.Accepts q (γ :: w) :=
  .cons e he hsource hletter (by simp [hnil])

/-! ## Monotonicity in the edges -/

theorem accepts_mono {A B : Automaton S Γ} (hedges : ∀ e ∈ A.edges, e ∈ B.edges)
    (hfinal : ∀ q ∈ A.final, q ∈ B.final) {q : S} {w : List Γ} (h : A.Accepts q w) :
    B.Accepts q w := by
  induction h with
  | nil h => exact .nil (hfinal _ h)
  | cons e he hsource hletter _ ih => exact .cons e (hedges _ he) hsource hletter ih

/-! ## `LeadsEach` is `Forall₂` -/

theorem leadsEach_forall₂ {A : Automaton S Γ} {w : List Γ} :
    ∀ (qs : List S) (parts : List (List S)), A.LeadsEach qs w parts →
      List.Forall₂ (fun q T => A.Leads q w T) qs parts := by
  intro qs
  induction qs with
  | nil =>
    intro parts h
    cases h
    exact .nil
  | cons q qs ih =>
    intro parts h
    cases h with
    | cons h1 h2 => exact .cons h1 (ih _ h2)

theorem leadsEach_of_forall₂ {A : Automaton S Γ} {w : List Γ} {qs : List S}
    {parts : List (List S)} (h : List.Forall₂ (fun q T => A.Leads q w T) qs parts) :
    A.LeadsEach qs w parts := by
  induction h with
  | nil => exact .nil
  | cons h1 _ ih => exact .cons h1 ih

theorem leadsEach_iff_forall₂ {A : Automaton S Γ} {w : List Γ} {qs : List S}
    {parts : List (List S)} :
    A.LeadsEach qs w parts ↔ List.Forall₂ (fun q T => A.Leads q w T) qs parts :=
  ⟨leadsEach_forall₂ qs parts, leadsEach_of_forall₂⟩

theorem leads_nil_iff {A : Automaton S Γ} {q : S} {T : List S} :
    A.Leads q [] T ↔ T = [q] := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact .nil

/-! ## Composition and factoring

These are the two facts that make `Leads` the prefix-composition of the automaton. -/

/-- **Composition.** Reading `w` from `q` into `T`, and all of `T` accepting `v`, is `q`
accepting `w ++ v`. -/
theorem accepts_append_of_leads {A : Automaton S Γ} {v : List Γ} :
    ∀ (w : List Γ) (q : S) (T : List S), A.Leads q w T → A.AcceptsAll T v →
      A.Accepts q (w ++ v) := by
  intro w
  induction w with
  | nil =>
    intro q T h hall
    rw [leads_nil_iff] at h
    subst h
    exact hall q (by simp)
  | cons γ w ih =>
    intro q T h hall
    cases h with
    | cons e he hsource hletter hparts =>
      refine .cons e he hsource hletter fun s hs => ?_
      obtain ⟨T', hT', hleads⟩ := forall₂_exists_of_mem (leadsEach_forall₂ _ _ hparts) hs
      exact ih s T' hleads (acceptsAll_flatten_iff.1 hall T' hT')

/-- Assemble one obligation set per item of a list, from an existence statement for each.
Constructive: no choice is used. -/
theorem exists_parts {A : Automaton S Γ} {α : Type*} {f : α → S} {g : α → List Γ}
    {v : List Γ} :
    ∀ l : List α, (∀ a ∈ l, ∃ T, A.Leads (f a) (g a) T ∧ A.AcceptsAll T v) →
      ∃ parts, List.Forall₂ (fun a T => A.Leads (f a) (g a) T) l parts ∧
        A.AcceptsAll parts.flatten v := by
  intro l
  induction l with
  | nil => exact fun _ => ⟨[], .nil, by simp [Automaton.AcceptsAll]⟩
  | cons a l ih =>
    intro h
    obtain ⟨T, hT, hTall⟩ := h a (by simp)
    obtain ⟨parts, hparts, hpall⟩ := ih fun b hb => h b (by simp [hb])
    refine ⟨T :: parts, .cons hT hparts, ?_⟩
    refine acceptsAll_flatten_iff.2 fun T' hT' => ?_
    rcases List.mem_cons.1 hT' with rfl | hT'
    · exact hTall
    · exact acceptsAll_flatten_iff.1 hpall T' hT'

/-- **Factoring.** If `q` accepts `w ++ v` then reading `w` leaves some obligation set all
of which accepts `v`. -/
theorem exists_leads_of_accepts_append {A : Automaton S Γ} {v : List Γ} :
    ∀ (w : List Γ) (q : S), A.Accepts q (w ++ v) →
      ∃ T, A.Leads q w T ∧ A.AcceptsAll T v := by
  intro w
  induction w with
  | nil =>
    intro q h
    exact ⟨[q], .nil, fun s hs => by rw [List.mem_singleton.1 hs]; exact h⟩
  | cons γ w ih =>
    intro q h
    cases h with
    | cons e he hsource hletter hrest =>
      obtain ⟨parts, hparts, hpall⟩ :=
        exists_parts (A := A) (f := fun s => s) (g := fun _ => w) (v := v) e.targets
          fun s hs => ih s (hrest s hs)
      exact ⟨parts.flatten, .cons e he hsource hletter (leadsEach_of_forall₂ hparts), hpall⟩

/-! ## The obligation sets a word leads to, computed -/

section Executable

variable [DecidableEq S] [DecidableEq Γ]

theorem mem_leadSets_iff {A : Automaton S Γ} :
    ∀ (w : List Γ) (q : S) (T : List S), T ∈ leadSets A q w ↔ A.Leads q w T := by
  intro w
  induction w with
  | nil =>
    intro q T
    simp [leadSets, leads_nil_iff]
  | cons γ w ih =>
    intro q T
    rw [leadSets]
    simp only [List.mem_flatMap, List.mem_filter, List.mem_map, Bool.and_eq_true,
      beq_iff_eq, List.mem_sections]
    constructor
    · rintro ⟨e, ⟨he, hsource, hletter⟩, ps, hps, rfl⟩
      refine .cons e he hsource hletter (leadsEach_of_forall₂ ?_)
      rw [List.forall₂_map_right_iff] at hps
      exact forall₂_flip (hps.imp fun a b hab => (ih b a).1 hab)
    · intro h
      cases h with
      | cons e he hsource hletter hparts =>
        refine ⟨e, ⟨he, hsource, hletter⟩, _, ?_, rfl⟩
        rw [List.forall₂_map_right_iff]
        exact forall₂_flip ((leadsEach_forall₂ _ _ hparts).imp
          fun a b hab => (ih a b).2 hab)

theorem mem_canon_iff {states T : List S} {q : S} :
    q ∈ canon states T ↔ q ∈ states ∧ q ∈ T := by simp [canon]

theorem canon_sublist {states T : List S} : List.Sublist (canon states T) states :=
  List.filter_sublist

theorem mem_canon_iff_of_subset {states T : List S} (h : ∀ q ∈ T, q ∈ states) (q : S) :
    q ∈ canon states T ↔ q ∈ T := by
  rw [mem_canon_iff]
  exact ⟨fun hq => hq.2, fun hq => ⟨h q hq, hq⟩⟩

theorem leadSets_subset {A : Automaton S Γ} {states : List S}
    (hA : ∀ e ∈ A.edges, ∀ q ∈ e.targets, q ∈ states) :
    ∀ (w : List Γ) (q : S), q ∈ states → ∀ T ∈ leadSets A q w, ∀ x ∈ T, x ∈ states := by
  intro w
  induction w with
  | nil =>
    intro q hq T hT x hx
    rw [leadSets, List.mem_singleton] at hT
    subst hT
    rw [List.mem_singleton] at hx
    exact hx ▸ hq
  | cons γ w ih =>
    intro q _ T hT x hx
    rw [leadSets] at hT
    simp only [List.mem_flatMap, List.mem_filter, List.mem_map, List.mem_sections] at hT
    obtain ⟨e, ⟨he, -⟩, ps, hps, rfl⟩ := hT
    rw [List.mem_flatten] at hx
    obtain ⟨T', hT', hx⟩ := hx
    rw [List.forall₂_map_right_iff] at hps
    obtain ⟨s, hs, hmem⟩ := forall₂_exists_of_mem hps hT'
    exact ih s (hA e he s hs) T' hmem x hx

/-! ## Sizes -/

omit [DecidableEq S] [DecidableEq Γ] in
theorem sum_map_const {α : Type*} {l : List α} {c : Nat} :
    (l.map fun _ => c).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih,
      Nat.succ_mul]; omega

omit [DecidableEq S] [DecidableEq Γ] in
theorem length_candidateEdges (states : List S) (letters : List Γ) :
    (candidateEdges states letters).length
      = states.length * (letters.length * 2 ^ states.length) := by
  simp [candidateEdges, List.length_flatMap]

omit [DecidableEq S] [DecidableEq Γ] in
theorem mem_candidateEdges {states : List S} {letters : List Γ} {e : Edge S Γ}
    (hsource : e.source ∈ states) (hletter : e.letter ∈ letters)
    (htargets : List.Sublist e.targets states) : e ∈ candidateEdges states letters := by
  refine List.mem_flatMap.2 ⟨e.source, hsource, List.mem_flatMap.2 ⟨e.letter, hletter, ?_⟩⟩
  exact List.mem_map.2 ⟨e.targets, List.mem_sublists.2 htargets, rfl⟩

omit [DecidableEq S] [DecidableEq Γ] in
/-- The edge count of an automaton whose edges are distinct candidates. -/
theorem length_edges_le {A : Automaton S Γ} {states : List S} {letters : List Γ}
    (hnodup : A.edges.Nodup) (hsub : ∀ e ∈ A.edges, e ∈ candidateEdges states letters) :
    A.edges.length ≤ states.length * (letters.length * 2 ^ states.length) := by
  rw [← length_candidateEdges states letters]
  exact hnodup.length_le_of_subset hsub


/-! ## Edge membership is all a round reads

`Automaton.Leads` mentions the automaton only through `e ∈ A.edges`, so two tables with the same
edge **members** lead to the same obligation sets and propose the same candidates. That is what
makes one round's output usable as the next round's input: a machine that inserts the candidates
one record at a time leaves a table that is member-equal to `satStep`'s, not equal to it. -/

omit [DecidableEq S] [DecidableEq Γ] in
theorem leads_edges_congr {B C : Automaton S Γ} (h : ∀ x, x ∈ B.edges ↔ x ∈ C.edges) :
    ∀ (w : List Γ) (q : S) (T : List S), B.Leads q w T → C.Leads q w T := by
  intro w
  induction w with
  | nil =>
    intro q T hL
    rw [leads_nil_iff] at hL
    subst hL
    exact .nil
  | cons γ w ih =>
    intro q T hL
    cases hL with
    | cons e he hsrc hlet hparts =>
      refine Automaton.Leads.cons e ((h e).1 he) hsrc hlet ?_
      rw [leadsEach_iff_forall₂] at hparts ⊢
      exact hparts.imp (fun a b hab => ih a b hab)


end Executable



/-! ## The saturation round -/

variable {P : Type u} {X : Type u}

/-! ### Saturation stabilizes

The edge set grows strictly at every round that adds something and is bounded by the
candidate universe, so a round that adds nothing — hence a saturated automaton — is reached
within the candidate count. That count is the **round bound**. -/

theorem length_lt_of_mem_not_mem {α : Type*} [DecidableEq α] {l₁ l₂ : List α}
    (hnodup : l₂.Nodup) {x : α} (hx : x ∈ l₁ ∪ l₂) (hx' : x ∉ l₂) :
    l₂.length < (l₁ ∪ l₂).length := by
  have hcons : (x :: l₂).Nodup := List.nodup_cons.2 ⟨hx', hnodup⟩
  have hsub : (x :: l₂) ⊆ l₁ ∪ l₂ := by
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hx
    · exact List.mem_union_iff.2 (Or.inr hy)
  have hle := hcons.length_le_of_subset hsub
  simp only [List.length_cons] at hle
  omega

theorem add_le_of_strictMono {f : Nat → Nat} :
    ∀ k : Nat, (∀ n, n < k → f n < f (n + 1)) → f 0 + k ≤ f k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro h
    have h1 := ih fun n hn => h n (by omega)
    have h2 := h k (by omega)
    omega

theorem targets_subset_of_mem_candidateEdges {states : List (P ⊕ X)} {letters : List Γ}
    {e : Edge (P ⊕ X) Γ} (h : e ∈ candidateEdges states letters) :
    ∀ q ∈ e.targets, q ∈ states := by
  rw [candidateEdges] at h
  simp only [List.mem_flatMap, List.mem_map, List.mem_sublists] at h
  obtain ⟨q, -, γ, -, T, hT, rfl⟩ := h
  exact fun x hx => hT.subset hx

section Saturation

variable [DecidableEq P] [DecidableEq X] [DecidableEq Γ]

theorem mem_satCandidates_iff {states : List (P ⊕ X)} {s : System P Γ}
    {A : Automaton (P ⊕ X) Γ} {e : Edge (P ⊕ X) Γ} :
    e ∈ satCandidates states s A ↔
      ∃ r ∈ s.rules, ∃ parts,
        List.Forall₂ (fun tg T => A.Leads (Sum.inl (Target.location tg))
          (Target.push tg) T) r.targets parts ∧
        e = ⟨Sum.inl r.source, r.pop, canon states parts.flatten⟩ := by
  rw [satCandidates]
  simp only [List.mem_flatMap, List.mem_map, List.mem_sections]
  constructor
  · rintro ⟨r, hr, ps, hps, rfl⟩
    refine ⟨r, hr, ps, ?_, rfl⟩
    rw [List.forall₂_map_right_iff] at hps
    exact forall₂_flip (hps.imp fun a b hab => (mem_leadSets_iff _ _ _).1 hab)
  · rintro ⟨r, hr, parts, hparts, rfl⟩
    refine ⟨r, hr, parts, ?_, rfl⟩
    rw [List.forall₂_map_right_iff]
    exact forall₂_flip (hparts.imp fun a b hab => (mem_leadSets_iff _ _ _).2 hab)

/-- A rule with no targets contributes an edge with an empty obligation set, which accepts
whatever follows: the vacuous branch of the system becomes the vacuous obligation of the
automaton. -/
theorem mem_satCandidates_of_targets_nil {states : List (P ⊕ X)} {s : System P Γ}
    {A : Automaton (P ⊕ X) Γ} {r : Rule P Γ} (hr : r ∈ s.rules) (hnil : r.targets = []) :
    (⟨Sum.inl r.source, r.pop, []⟩ : Edge (P ⊕ X) Γ) ∈ satCandidates states s A := by
  refine mem_satCandidates_iff.2 ⟨r, hr, [], ?_, ?_⟩
  · rw [hnil]; exact .nil
  · simp [canon]

theorem edges_subset_satStep {states : List (P ⊕ X)} {s : System P Γ}
    {A : Automaton (P ⊕ X) Γ} : ∀ e ∈ A.edges, e ∈ (satStep states s A).edges := by
  intro e he
  exact List.mem_union_iff.2 (Or.inr he)

theorem final_satStep {states : List (P ⊕ X)} {s : System P Γ}
    {A : Automaton (P ⊕ X) Γ} : (satStep states s A).final = A.final := rfl

/-- **The round is closed when it adds nothing.** If every edge the round proposes is
already present, the automaton is saturated for the system. -/
theorem satClosed_of_satStep_subset {states : List (P ⊕ X)} {s : System P Γ}
    {A : Automaton (P ⊕ X) Γ}
    (hstates : ∀ e ∈ A.edges, ∀ q ∈ e.targets, q ∈ states)
    (hroots : ∀ r ∈ s.rules, ∀ tg ∈ r.targets, (Sum.inl tg.location : P ⊕ X) ∈ states)
    (h : ∀ e ∈ (satStep states s A).edges, e ∈ A.edges) : SatClosed s A := by
  intro r hr parts hparts
  have hmem : (⟨Sum.inl r.source, r.pop, canon states parts.flatten⟩ :
      Edge (P ⊕ X) Γ) ∈ A.edges :=
    h _ (List.mem_union_iff.2 (Or.inl (mem_satCandidates_iff.2 ⟨r, hr, parts, hparts, rfl⟩)))
  refine ⟨_, hmem, rfl, rfl, ?_⟩
  refine mem_canon_iff_of_subset (fun q hq => ?_)
  rw [List.mem_flatten] at hq
  obtain ⟨T, hT, hq⟩ := hq
  obtain ⟨tg, htg, hleads⟩ := forall₂_exists_of_mem (forall₂_flip hparts) hT
  exact leadSets_subset hstates _ _ (hroots r hr tg htg) T
    ((mem_leadSets_iff _ _ _).2 hleads) q hq

/-! ### The round stays inside the candidate universe -/

theorem satCandidates_subset_candidateEdges {states : List (P ⊕ X)} {letters : List Γ}
    {s : System P Γ} {A : Automaton (P ⊕ X) Γ}
    (hsource : ∀ r ∈ s.rules, (Sum.inl r.source : P ⊕ X) ∈ states)
    (hpop : ∀ r ∈ s.rules, r.pop ∈ letters) :
    ∀ e ∈ satCandidates states s A, e ∈ candidateEdges states letters := by
  intro e he
  obtain ⟨r, hr, parts, -, rfl⟩ := mem_satCandidates_iff.1 he
  refine mem_candidateEdges ?_ ?_ ?_
  · exact hsource r hr
  · exact hpop r hr
  · exact canon_sublist

theorem satStep_subset_candidateEdges {states : List (P ⊕ X)} {letters : List Γ}
    {s : System P Γ} {A : Automaton (P ⊕ X) Γ}
    (hA : ∀ e ∈ A.edges, e ∈ candidateEdges states letters)
    (hsource : ∀ r ∈ s.rules, (Sum.inl r.source : P ⊕ X) ∈ states)
    (hpop : ∀ r ∈ s.rules, r.pop ∈ letters) :
    ∀ e ∈ (satStep states s A).edges, e ∈ candidateEdges states letters := by
  intro e he
  rcases List.mem_union_iff.1 he with he | he
  · exact satCandidates_subset_candidateEdges hsource hpop e he
  · exact hA e he

theorem satStep_nodup {states : List (P ⊕ X)} {s : System P Γ}
    {A : Automaton (P ⊕ X) Γ} (h : A.edges.Nodup) : (satStep states s A).edges.Nodup :=
  List.Nodup.union _ h

/-! ### Iterating the round -/

theorem edges_subset_saturate {states : List (P ⊕ X)} {s : System P Γ}
    {A : Automaton (P ⊕ X) Γ} :
    ∀ (n : Nat), ∀ e ∈ A.edges, e ∈ (saturate states s A n).edges := by
  intro n
  induction n with
  | zero => exact fun e he => he
  | succ n ih => exact fun e he => edges_subset_satStep e (ih e he)

theorem final_saturate {states : List (P ⊕ X)} {s : System P Γ}
    {A : Automaton (P ⊕ X) Γ} : ∀ n, (saturate states s A n).final = A.final := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [saturate, final_satStep, ih]

theorem saturate_nodup {states : List (P ⊕ X)} {s : System P Γ}
    {A : Automaton (P ⊕ X) Γ} (h : A.edges.Nodup) :
    ∀ n, (saturate states s A n).edges.Nodup := by
  intro n
  induction n with
  | zero => exact h
  | succ n ih => exact satStep_nodup ih

theorem saturate_subset_candidateEdges {states : List (P ⊕ X)} {letters : List Γ}
    {s : System P Γ} {A : Automaton (P ⊕ X) Γ}
    (hA : ∀ e ∈ A.edges, e ∈ candidateEdges states letters)
    (hsource : ∀ r ∈ s.rules, (Sum.inl r.source : P ⊕ X) ∈ states)
    (hpop : ∀ r ∈ s.rules, r.pop ∈ letters) :
    ∀ n, ∀ e ∈ (saturate states s A n).edges, e ∈ candidateEdges states letters := by
  intro n
  induction n with
  | zero => exact hA
  | succ n ih => exact satStep_subset_candidateEdges ih hsource hpop

/-- **The edge count of every round is bounded** by the candidate universe. -/
theorem length_edges_saturate_le {states : List (P ⊕ X)} {letters : List Γ}
    {s : System P Γ} {A : Automaton (P ⊕ X) Γ} (hnodup : A.edges.Nodup)
    (hA : ∀ e ∈ A.edges, e ∈ candidateEdges states letters)
    (hsource : ∀ r ∈ s.rules, (Sum.inl r.source : P ⊕ X) ∈ states)
    (hpop : ∀ r ∈ s.rules, r.pop ∈ letters) (n : Nat) :
    (saturate states s A n).edges.length
      ≤ states.length * (letters.length * 2 ^ states.length) :=
  length_edges_le (saturate_nodup hnodup n) (saturate_subset_candidateEdges hA hsource hpop n)

/-- Within the candidate count some round adds nothing. -/
theorem exists_satStep_subset {states : List (P ⊕ X)} {letters : List Γ}
    {s : System P Γ} {A : Automaton (P ⊕ X) Γ} (hnodup : A.edges.Nodup)
    (hA : ∀ e ∈ A.edges, e ∈ candidateEdges states letters)
    (hsource : ∀ r ∈ s.rules, (Sum.inl r.source : P ⊕ X) ∈ states)
    (hpop : ∀ r ∈ s.rules, r.pop ∈ letters) :
    ∃ n ≤ states.length * (letters.length * 2 ^ states.length),
      ∀ e ∈ (satStep states s (saturate states s A n)).edges,
        e ∈ (saturate states s A n).edges := by
  set N := states.length * (letters.length * 2 ^ states.length) with hN
  by_contra hcon
  push Not at hcon
  have hstrict : ∀ n, n < N + 1 →
      (saturate states s A n).edges.length < (saturate states s A (n + 1)).edges.length := by
    intro n hn
    obtain ⟨x, hx, hx'⟩ := hcon n (by omega)
    exact length_lt_of_mem_not_mem (saturate_nodup hnodup n) hx hx'
  have hgrow := add_le_of_strictMono
    (f := fun n => (saturate states s A n).edges.length) (N + 1) hstrict
  have hbound := length_edges_saturate_le (letters := letters) hnodup hA hsource hpop (N + 1)
  omega

theorem targets_states_saturate {states : List (P ⊕ X)} {letters : List Γ}
    {s : System P Γ} {A : Automaton (P ⊕ X) Γ}
    (hA : ∀ e ∈ A.edges, e ∈ candidateEdges states letters)
    (hsource : ∀ r ∈ s.rules, (Sum.inl r.source : P ⊕ X) ∈ states)
    (hpop : ∀ r ∈ s.rules, r.pop ∈ letters) (n : Nat) :
    ∀ e ∈ (saturate states s A n).edges, ∀ q ∈ e.targets, q ∈ states := fun e he =>
  targets_subset_of_mem_candidateEdges (saturate_subset_candidateEdges hA hsource hpop n e he)

/-- **The round bound.** A saturated automaton is reached within
`|states| · |letters| · 2 ^ |states|` rounds. -/
theorem exists_satClosed_saturate {states : List (P ⊕ X)} {letters : List Γ}
    {s : System P Γ} {A : Automaton (P ⊕ X) Γ} (hnodup : A.edges.Nodup)
    (hA : ∀ e ∈ A.edges, e ∈ candidateEdges states letters)
    (hsource : ∀ r ∈ s.rules, (Sum.inl r.source : P ⊕ X) ∈ states)
    (hpop : ∀ r ∈ s.rules, r.pop ∈ letters)
    (hroots : ∀ r ∈ s.rules, ∀ tg ∈ r.targets, (Sum.inl tg.location : P ⊕ X) ∈ states) :
    ∃ n ≤ states.length * (letters.length * 2 ^ states.length),
      SatClosed s (saturate states s A n) := by
  obtain ⟨n, hn, hsub⟩ := exists_satStep_subset (letters := letters) hnodup hA hsource hpop
  exact ⟨n, hn, satClosed_of_satStep_subset
    (targets_states_saturate hA hsource hpop n) hroots hsub⟩

/-! ### A round that adds nothing is a literal fixed point -/

theorem union_eq_right {α : Type*} [DecidableEq α] :
    ∀ {l₁ l₂ : List α}, (∀ x ∈ l₁, x ∈ l₂) → l₁ ∪ l₂ = l₂
  | [], _, _ => rfl
  | a :: l₁, l₂, h => by
      rw [List.cons_union, union_eq_right fun x hx => h x (List.mem_cons_of_mem _ hx),
        List.insert_of_mem (h a (by simp))]

theorem satStep_eq_self {states : List (P ⊕ X)} {s : System P Γ}
    {A : Automaton (P ⊕ X) Γ} (h : ∀ e ∈ (satStep states s A).edges, e ∈ A.edges) :
    satStep states s A = A := by
  have hcand : ∀ e ∈ satCandidates states s A, e ∈ A.edges := fun e he =>
    h e (List.mem_union_iff.2 (Or.inl he))
  rw [satStep, union_eq_right hcand]

theorem saturate_eq_of_stable {states : List (P ⊕ X)} {s : System P Γ}
    {A : Automaton (P ⊕ X) Γ} {k : Nat}
    (hk : satStep states s (saturate states s A k) = saturate states s A k) :
    ∀ n, k ≤ n → saturate states s A n = saturate states s A k := by
  intro n
  induction n with
  | zero =>
    intro h
    obtain rfl : k = 0 := Nat.le_zero.1 h
    rfl
  | succ n ih =>
    intro h
    rcases Nat.eq_or_lt_of_le h with hkn | hkn
    · rw [← hkn]
    · rw [saturate, ih (by omega), hk]

/-- **The fixed point at the bound.** Every round at or past the candidate count is
saturated for the system. -/
theorem satClosed_saturate_of_le {states : List (P ⊕ X)} {letters : List Γ}
    {s : System P Γ} {A : Automaton (P ⊕ X) Γ} (hnodup : A.edges.Nodup)
    (hA : ∀ e ∈ A.edges, e ∈ candidateEdges states letters)
    (hsource : ∀ r ∈ s.rules, (Sum.inl r.source : P ⊕ X) ∈ states)
    (hpop : ∀ r ∈ s.rules, r.pop ∈ letters)
    (hroots : ∀ r ∈ s.rules, ∀ tg ∈ r.targets, (Sum.inl tg.location : P ⊕ X) ∈ states)
    {n : Nat} (hn : states.length * (letters.length * 2 ^ states.length) ≤ n) :
    SatClosed s (saturate states s A n) := by
  obtain ⟨k, hk, hsub⟩ := exists_satStep_subset (letters := letters) hnodup hA hsource hpop
  rw [saturate_eq_of_stable (satStep_eq_self hsub) n (by omega)]
  exact satClosed_of_satStep_subset (targets_states_saturate hA hsource hpop k) hroots hsub

end Saturation

section Congr

variable {P : Type u} {X : Type u}
variable [DecidableEq P] [DecidableEq X] [DecidableEq Γ]

/-- **The candidates a round proposes depend only on the table's members.** -/
theorem satCandidates_mem_congr {states : List (P ⊕ X)} {s : System P Γ}
    {B C : Automaton (P ⊕ X) Γ} (h : ∀ x, x ∈ B.edges ↔ x ∈ C.edges)
    (e : Edge (P ⊕ X) Γ) :
    e ∈ satCandidates states s B ↔ e ∈ satCandidates states s C := by
  rw [mem_satCandidates_iff, mem_satCandidates_iff]
  constructor
  · rintro ⟨r, hr, parts, hp, he⟩
    exact ⟨r, hr, parts, hp.imp (fun a b hab => leads_edges_congr h _ _ _ hab), he⟩
  · rintro ⟨r, hr, parts, hp, he⟩
    exact ⟨r, hr, parts, hp.imp
      (fun a b hab => leads_edges_congr (fun x => (h x).symm) _ _ _ hab), he⟩

/-- **And so does one round's table.** -/
theorem satStep_mem_congr {states : List (P ⊕ X)} {s : System P Γ}
    {B C : Automaton (P ⊕ X) Γ} (h : ∀ x, x ∈ B.edges ↔ x ∈ C.edges)
    (x : Edge (P ⊕ X) Γ) :
    x ∈ (satStep states s B).edges ↔ x ∈ (satStep states s C).edges := by
  show x ∈ satCandidates states s B ∪ B.edges ↔ x ∈ satCandidates states s C ∪ C.edges
  rw [List.mem_union_iff, List.mem_union_iff, satCandidates_mem_congr h x, h x]

/-- **And so do any number of rounds.** -/
theorem saturate_mem_congr {states : List (P ⊕ X)} {s : System P Γ} :
    ∀ (n : Nat) {B C : Automaton (P ⊕ X) Γ}, (∀ x, x ∈ B.edges ↔ x ∈ C.edges) →
      ∀ x, x ∈ (saturate states s B n).edges ↔ x ∈ (saturate states s C n).edges := by
  intro n
  induction n with
  | zero => intro B C h x; exact h x
  | succ n ih =>
    intro B C h x
    exact satStep_mem_congr (fun y => ih h y) x

/-- **One round, then the rest**: the machine runs a round and iterates on what it leaves, which
is the same automaton as iterating and then rounding. -/
theorem saturate_succ_shift {states : List (P ⊕ X)} {s : System P Γ} :
    ∀ (n : Nat) (A : Automaton (P ⊕ X) Γ),
      saturate states s A (n + 1) = saturate states s (satStep states s A) n := by
  intro n
  induction n with
  | zero => intro A; rfl
  | succ n ih =>
    intro A
    show satStep states s (saturate states s A (n + 1)) = _
    rw [ih A]
    rfl

/-- **Saturation only adds edges**: the final states are the input's, at every round. -/
theorem saturate_final {states : List (P ⊕ X)} {s : System P Γ} :
    ∀ (n : Nat) (A : Automaton (P ⊕ X) Γ), (saturate states s A n).final = A.final := by
  intro n
  induction n with
  | zero => intro A; rfl
  | succ n ih => intro A; exact ih A

/-- **Rounds compose**: `k + n` rounds are `n` rounds on what `k` rounds leave. -/
theorem saturate_add {states : List (P ⊕ X)} {s : System P Γ} :
    ∀ (n k : Nat) (A : Automaton (P ⊕ X) Γ),
      saturate states s A (k + n) = saturate states s (saturate states s A k) n := by
  intro n
  induction n with
  | zero => intro k A; rfl
  | succ n ih =>
    intro k A
    show satStep states s (saturate states s A (k + n)) = _
    rw [ih k A]
    rfl

end Congr

/-! ## The correctness direction: reachability implies acceptance -/

/-- **Completeness of saturation.** If `A` is saturated for the system and contains an
automaton `A₀` denoting the target set, then every configuration from which the system
reaches the target set is accepted by `A`.

This is the direction that uses the saturation rule. The converse — that everything `A`
accepts does reach the target set — is **not** proved here; see
`docs/projects/computability/apds-saturation.md`. -/
theorem accepts_of_reaches {s : System P Γ} {A A₀ : Automaton (P ⊕ X) Γ}
    (hclosed : SatClosed s A) (hedges : ∀ e ∈ A₀.edges, e ∈ A.edges)
    (hfinal : ∀ q ∈ A₀.final, q ∈ A.final) {tgt : Config P Γ → Prop}
    (htarget : ∀ c, tgt c → configSet A₀ c) {c : Config P Γ} (h : s.Reaches tgt c) :
    configSet A c := by
  induction h with
  | leaf hc => exact accepts_mono hedges hfinal (htarget _ hc)
  | @rule c r hr hsource rest hstack _ ih =>
    obtain ⟨parts, hparts, hpall⟩ :=
      exists_parts (A := A) (f := fun tg => (Sum.inl (Target.location tg) : P ⊕ X))
        (g := Target.push) (v := rest) r.targets
        fun tg htg => exists_leads_of_accepts_append _ _ (ih tg htg)
    obtain ⟨e, he, hesource, hletter, htargets⟩ := hclosed r hr parts hparts
    show A.Accepts (Sum.inl c.location) c.stack
    rw [hstack]
    exact Automaton.Accepts.cons e he (by rw [hesource, hsource]) hletter
      fun q hq => hpall q ((htargets q).1 hq)

/-- **Completeness, relativized to a domain of states.** The target-set hypothesis is
needed only at configurations whose control location satisfies `Dom`, which is enough when
`Dom` holds of every location a rule can enter. -/
theorem accepts_of_reaches_dom {s : System P Γ} {A A₀ : Automaton (P ⊕ X) Γ}
    {Dom : (P ⊕ X) → Prop} (hclosed : SatClosed s A)
    (hedges : ∀ e ∈ A₀.edges, e ∈ A.edges) (hfinal : ∀ q ∈ A₀.final, q ∈ A.final)
    {tgt : Config P Γ → Prop}
    (htarget : ∀ c, Dom (Sum.inl c.location) → tgt c → configSet A₀ c)
    (hdomRule : ∀ r ∈ s.rules, ∀ tg ∈ r.targets, Dom (Sum.inl (Target.location tg)))
    {c : Config P Γ} (h : s.Reaches tgt c) : Dom (Sum.inl c.location) → configSet A c := by
  induction h with
  | @leaf c hc => exact fun hdom => accepts_mono hedges hfinal (htarget c hdom hc)
  | @rule c r hr hsource rest hstack _ ih =>
    intro _
    obtain ⟨parts, hparts, hpall⟩ :=
      exists_parts (A := A) (f := fun tg => (Sum.inl (Target.location tg) : P ⊕ X))
        (g := Target.push) (v := rest) r.targets
        fun tg htg => exists_leads_of_accepts_append _ _ (ih tg htg (hdomRule r hr tg htg))
    obtain ⟨e, he, hesource, hletter, htargets⟩ := hclosed r hr parts hparts
    show A.Accepts (Sum.inl c.location) c.stack
    rw [hstack]
    exact Automaton.Accepts.cons e he (by rw [hesource, hsource]) hletter
      fun q hq => hpall q ((htargets q).1 hq)

/-! ## Executable acceptance -/

section Check

variable [DecidableEq S] [DecidableEq Γ]

omit [DecidableEq S] [DecidableEq Γ] in
theorem accepts_nil_iff {A : Automaton S Γ} {q : S} : A.Accepts q [] ↔ q ∈ A.final := by
  constructor
  · intro h; cases h with | nil h => exact h
  · exact Automaton.Accepts.nil

omit [DecidableEq S] [DecidableEq Γ] in
theorem accepts_cons_iff {A : Automaton S Γ} {q : S} {γ : Γ} {w : List Γ} :
    A.Accepts q (γ :: w) ↔
      ∃ e ∈ A.edges, e.source = q ∧ e.letter = γ ∧ ∀ t ∈ e.targets, A.Accepts t w := by
  constructor
  · intro h
    cases h with
    | cons e he hsource hletter hrest => exact ⟨e, he, hsource, hletter, hrest⟩
  · rintro ⟨e, he, hsource, hletter, hrest⟩
    exact .cons e he hsource hletter hrest

/-- **The executable acceptance check is correct.** -/
theorem acceptsCheck_eq_true_iff {A : Automaton S Γ} :
    ∀ (w : List Γ) (q : S), acceptsCheck A q w = true ↔ A.Accepts q w := by
  intro w
  induction w with
  | nil =>
    intro q
    rw [acceptsCheck, accepts_nil_iff]
    simp
  | cons γ w ih =>
    intro q
    rw [acceptsCheck, accepts_cons_iff]
    simp only [List.any_eq_true, List.mem_filter, List.all_eq_true, Bool.and_eq_true,
      beq_iff_eq]
    constructor
    · rintro ⟨e, ⟨he, hsource, hletter⟩, hall⟩
      exact ⟨e, he, hsource, hletter, fun t ht => (ih t).1 (hall t ht)⟩
    · rintro ⟨e, he, hsource, hletter, hall⟩
      exact ⟨e, ⟨he, hsource, hletter⟩, fun t ht => (ih t).2 (hall t ht)⟩

/-! ## Acceptance, through the obligation sets

Reading a word from a state and then accepting the empty word is exactly: some obligation set the
word leads to is **entirely final**. That is the shape a machine can decide from a suffix table —
one set at a time, one declaration at a time — and it is what the acceptance pass computes. -/

omit [DecidableEq S] [DecidableEq Γ] in
/-- **Acceptance is a final obligation set.** -/
theorem accepts_iff_exists_leads_final {A : Automaton S Γ} (q : S) (w : List Γ) :
    A.Accepts q w ↔ ∃ T, A.Leads q w T ∧ ∀ p ∈ T, p ∈ A.final := by
  constructor
  · intro h
    have h' : A.Accepts q (w ++ []) := by rw [List.append_nil]; exact h
    obtain ⟨T, hT, hall⟩ := exists_leads_of_accepts_append w q h'
    exact ⟨T, hT, fun p hp => (accepts_nil_iff).1 (hall p hp)⟩
  · intro ⟨T, hT, hfin⟩
    have h := accepts_append_of_leads w q T hT (fun p hp => (accepts_nil_iff).2 (hfin p hp))
    rw [List.append_nil] at h
    exact h

omit [DecidableEq S] [DecidableEq Γ] in
/-- **Acceptance reads the edges only through membership.** Two automata with the same final
states whose edge lists have the same members accept the same words — which is what lets a machine
whose table is only *member-equal* to the saturation's decide the saturation's own question. -/
theorem accepts_edges_congr {B C : Automaton S Γ} (h : ∀ x, x ∈ B.edges ↔ x ∈ C.edges)
    (hf : B.final = C.final) (q : S) (w : List Γ) : B.Accepts q w ↔ C.Accepts q w := by
  rw [accepts_iff_exists_leads_final, accepts_iff_exists_leads_final]
  constructor
  · intro ⟨T, hT, hall⟩
    exact ⟨T, leads_edges_congr h w q T hT, fun p hp => hf ▸ hall p hp⟩
  · intro ⟨T, hT, hall⟩
    exact ⟨T, leads_edges_congr (fun x => (h x).symm) w q T hT, fun p hp => hf ▸ hall p hp⟩

/-- **And so does the executable check.** -/
theorem acceptsCheck_edges_congr {B C : Automaton S Γ} (h : ∀ x, x ∈ B.edges ↔ x ∈ C.edges)
    (hf : B.final = C.final) (q : S) (w : List Γ) : acceptsCheck B q w = acceptsCheck C q w := by
  rw [Bool.eq_iff_iff, acceptsCheck_eq_true_iff, acceptsCheck_eq_true_iff]
  exact accepts_edges_congr h hf q w

omit [DecidableEq S] [DecidableEq Γ] in
/-- Each part of a `LeadsEach` is some state's. -/
theorem forall₂_leads_mem {A : Automaton S Γ} {w : List Γ} :
    ∀ {ts : List S} {parts : List (List S)},
      List.Forall₂ (fun q T => A.Leads q w T) ts parts →
      ∀ part ∈ parts, ∃ t ∈ ts, A.Leads t w part := by
  intro ts parts h
  induction h with
  | nil => intro part hp; simp at hp
  | @cons t pt ts' pts' hlead _ ih =>
    intro part hp
    rcases List.mem_cons.1 hp with rfl | hrest
    · exact ⟨t, List.mem_cons_self .., hlead⟩
    · obtain ⟨t', ht', hl'⟩ := ih part hrest
      exact ⟨t', List.mem_cons_of_mem _ ht', hl'⟩

omit [DecidableEq S] [DecidableEq Γ] in
/-- **The obligation sets stay inside the declarations.** Every state a word leads to is a target
of some edge, or the state the reading started from. -/
theorem leads_mem_states {A : Automaton S Γ} {states : List S}
    (hstates : ∀ e ∈ A.edges, ∀ q ∈ e.targets, q ∈ states) :
    ∀ (w : List Γ) (q : S), q ∈ states → ∀ (T : List S), A.Leads q w T → ∀ p ∈ T, p ∈ states := by
  intro w
  induction w with
  | nil =>
    intro q hq T hL p hp
    rw [leads_nil_iff] at hL
    subst hL
    rw [List.mem_singleton] at hp
    exact hp ▸ hq
  | cons γ w ih =>
    intro q _ T hL p hp
    cases hL with
    | cons e he _ _ hparts =>
      rw [leadsEach_iff_forall₂] at hparts
      rw [List.mem_flatten] at hp
      obtain ⟨part, hpart, hmem⟩ := hp
      obtain ⟨t, ht, hlt⟩ := forall₂_leads_mem hparts part hpart
      exact ih t (hstates e he t ht) part hlt p hmem

end Check

/-! ## Soundness: acceptance implies reachability

The argument fixes a semantic interpretation of the automaton's states and shows every edge
is *locally valid* for it, which avoids any index on how old an edge is. The interpretation
sends a control root to the reachability question and an auxiliary state to acceptance by
the input automaton; local validity of an edge `q --γ--> T` says that if every obligation
in `T` holds of `rest`, then `q` holds of `γ :: rest`. Validity of the initial edges is
`NoRootTargets` together with the exact denotation of the target set; validity is preserved
by a round because a new root edge composes the previous round's `Leads` on each replacement
word with one `Reaches` step; and acceptance then transfers by a plain induction. -/

section Soundness

variable {P : Type u} {X : Type u}

/-- The semantic interpretation: a control root asks the reachability question, an auxiliary
state asks acceptance by the input automaton. -/
def Interp (s : System P Γ) (tgt : Config P Γ → Prop) (A₀ : Automaton (P ⊕ X) Γ) :
    (P ⊕ X) → List Γ → Prop
  | Sum.inl p, w => s.Reaches tgt ⟨p, w⟩
  | Sum.inr x, w => A₀.Accepts (Sum.inr x) w

/-- An edge is locally valid for the interpretation: if every obligation holds of the rest
of the word, the source holds of the letter followed by that rest. -/
def EdgeValid (s : System P Γ) (tgt : Config P Γ → Prop) (A₀ : Automaton (P ⊕ X) Γ)
    (e : Edge (P ⊕ X) Γ) : Prop :=
  ∀ rest : List Γ, (∀ t ∈ e.targets, Interp s tgt A₀ t rest) →
    Interp s tgt A₀ e.source (e.letter :: rest)

/-- Acceptance by the input automaton gives the interpretation everywhere, using the exact
denotation of the target set at the roots. -/
theorem interp_of_accepts_base {s : System P Γ} {tgt : Config P Γ → Prop}
    {A₀ : Automaton (P ⊕ X) Γ} (hdenote : ∀ c, configSet A₀ c → tgt c) :
    ∀ (q : P ⊕ X) (w : List Γ), A₀.Accepts q w → Interp s tgt A₀ q w := by
  intro q w h
  cases q with
  | inl p => exact System.Reaches.leaf (hdenote ⟨p, w⟩ h)
  | inr x => exact h

/-- **The base case, including the final states.** -/
theorem interp_final_base {s : System P Γ} {tgt : Config P Γ → Prop}
    {A₀ : Automaton (P ⊕ X) Γ} (hdenote : ∀ c, configSet A₀ c → tgt c) :
    ∀ q ∈ A₀.final, Interp s tgt A₀ q [] := fun q hq =>
  interp_of_accepts_base hdenote q [] (.nil hq)

/-- **The initial edges are valid**, by `NoRootTargets` — every obligation of an initial
edge is an auxiliary state, where the interpretation is exactly acceptance — together with
the exact denotation of the target set. -/
theorem edgeValid_base {s : System P Γ} {tgt : Config P Γ → Prop}
    {A₀ : Automaton (P ⊕ X) Γ} (hroot : NoRootTargets A₀)
    (hdenote : ∀ c, configSet A₀ c → tgt c) {e : Edge (P ⊕ X) Γ} (he : e ∈ A₀.edges) :
    EdgeValid s tgt A₀ e := by
  intro rest hobl
  refine interp_of_accepts_base hdenote _ _ (.cons e he rfl rfl fun t ht => ?_)
  obtain ⟨x, hx⟩ := hroot e he t ht
  subst hx
  exact hobl _ ht

/-- **Acceptance transfers to the interpretation**, by induction on the acceptance tree. -/
theorem interp_of_accepts {s : System P Γ} {tgt : Config P Γ → Prop}
    {A₀ A : Automaton (P ⊕ X) Γ} (hvalid : ∀ e ∈ A.edges, EdgeValid s tgt A₀ e)
    (hfinal : ∀ q ∈ A.final, Interp s tgt A₀ q []) {q : P ⊕ X} {w : List Γ}
    (h : A.Accepts q w) : Interp s tgt A₀ q w := by
  induction h with
  | nil hq => exact hfinal _ hq
  | cons e he hsource hletter _ ih =>
    subst hsource
    subst hletter
    exact hvalid e he _ ih

/-- **Validity composes along `Leads`**, by induction on the word. -/
theorem interp_of_leads {s : System P Γ} {tgt : Config P Γ → Prop}
    {A₀ A : Automaton (P ⊕ X) Γ} (hvalid : ∀ e ∈ A.edges, EdgeValid s tgt A₀ e) :
    ∀ (w : List Γ) (q : P ⊕ X) (T : List (P ⊕ X)) (rest : List Γ), A.Leads q w T →
      (∀ t ∈ T, Interp s tgt A₀ t rest) → Interp s tgt A₀ q (w ++ rest) := by
  intro w
  induction w with
  | nil =>
    intro q T rest h hobl
    rw [leads_nil_iff] at h
    subst h
    exact hobl q (by simp)
  | cons γ w ih =>
    intro q T rest h hobl
    cases h with
    | cons e he hsource hletter hparts =>
      subst hsource
      subst hletter
      refine hvalid e he (w ++ rest) fun t ht => ?_
      obtain ⟨T', hT', hleads⟩ := forall₂_exists_of_mem (leadsEach_forall₂ _ _ hparts) ht
      exact ih t T' rest hleads fun u hu =>
        hobl u (List.mem_flatten.2 ⟨T', hT', hu⟩)

section Rounds

variable [DecidableEq P] [DecidableEq X] [DecidableEq Γ]

/-- **A round preserves validity.** A newly added root edge is valid by composing the
previous round's `Leads` on each replacement word and taking one `Reaches` step; a rule with
no targets gives an edge with no obligations and a step with nothing to discharge. -/
theorem edgeValid_satStep {states : List (P ⊕ X)} {s : System P Γ}
    {tgt : Config P Γ → Prop} {A₀ A : Automaton (P ⊕ X) Γ}
    (hstates : ∀ e ∈ A.edges, ∀ q ∈ e.targets, q ∈ states)
    (hroots : ∀ r ∈ s.rules, ∀ tg ∈ r.targets, (Sum.inl tg.location : P ⊕ X) ∈ states)
    (hvalid : ∀ e ∈ A.edges, EdgeValid s tgt A₀ e) :
    ∀ e ∈ (satStep states s A).edges, EdgeValid s tgt A₀ e := by
  intro e he
  rcases List.mem_union_iff.1 he with he | he
  · obtain ⟨r, hr, parts, hparts, rfl⟩ := mem_satCandidates_iff.1 he
    intro rest hobl
    show s.Reaches tgt ⟨r.source, r.pop :: rest⟩
    refine System.Reaches.rule r hr rfl rest rfl fun tg htg => ?_
    obtain ⟨T, hT, hleads⟩ := forall₂_exists_of_mem hparts htg
    refine interp_of_leads hvalid _ _ T rest hleads fun t ht => ?_
    refine hobl t (mem_canon_iff.2 ⟨?_, List.mem_flatten.2 ⟨T, hT, ht⟩⟩)
    exact leadSets_subset hstates _ _ (hroots r hr tg htg) T
      ((mem_leadSets_iff _ _ _).2 hleads) t ht
  · exact hvalid e he

/-- Every round's edges are valid. -/
theorem edgeValid_saturate {states : List (P ⊕ X)} {letters : List Γ} {s : System P Γ}
    {tgt : Config P Γ → Prop} {A₀ : Automaton (P ⊕ X) Γ} (hroot : NoRootTargets A₀)
    (hdenote : ∀ c, configSet A₀ c → tgt c)
    (hA : ∀ e ∈ A₀.edges, e ∈ candidateEdges states letters)
    (hsource : ∀ r ∈ s.rules, (Sum.inl r.source : P ⊕ X) ∈ states)
    (hpop : ∀ r ∈ s.rules, r.pop ∈ letters)
    (hroots : ∀ r ∈ s.rules, ∀ tg ∈ r.targets, (Sum.inl tg.location : P ⊕ X) ∈ states) :
    ∀ (n : Nat), ∀ e ∈ (saturate states s A₀ n).edges, EdgeValid s tgt A₀ e := by
  intro n
  induction n with
  | zero => exact fun e he => edgeValid_base hroot hdenote he
  | succ n ih =>
    exact edgeValid_satStep (targets_states_saturate hA hsource hpop n) hroots ih

/-- **Soundness of saturation.** Every configuration a saturated round accepts is one from
which the system reaches the target set. -/
theorem reaches_of_accepts {states : List (P ⊕ X)} {letters : List Γ} {s : System P Γ}
    {tgt : Config P Γ → Prop} {A₀ : Automaton (P ⊕ X) Γ} (hroot : NoRootTargets A₀)
    (hdenote : ∀ c, configSet A₀ c → tgt c)
    (hA : ∀ e ∈ A₀.edges, e ∈ candidateEdges states letters)
    (hsource : ∀ r ∈ s.rules, (Sum.inl r.source : P ⊕ X) ∈ states)
    (hpop : ∀ r ∈ s.rules, r.pop ∈ letters)
    (hroots : ∀ r ∈ s.rules, ∀ tg ∈ r.targets, (Sum.inl tg.location : P ⊕ X) ∈ states)
    (n : Nat) {c : Config P Γ} (h : configSet (saturate states s A₀ n) c) :
    s.Reaches tgt c := by
  have hfinal : ∀ q ∈ (saturate states s A₀ n).final, Interp s tgt A₀ q [] := by
    rw [final_saturate n]
    exact interp_final_base hdenote
  exact interp_of_accepts
    (edgeValid_saturate (letters := letters) hroot hdenote hA hsource hpop hroots n) hfinal h

/-! ### Relativized to a domain of states

The target-set hypotheses are needed only at the control roots the construction can ever
look at. `Dom` names those; the solver then applies to a target set that is described
exactly only there, which is what a target automaton built from finite data can achieve. -/

omit [DecidableEq P] [DecidableEq X] [DecidableEq Γ] in
theorem interp_of_accepts_base_dom {s : System P Γ} {tgt : Config P Γ → Prop}
    {A₀ : Automaton (P ⊕ X) Γ} {Dom : (P ⊕ X) → Prop}
    (hdenote : ∀ p : P, Dom (Sum.inl p) → ∀ β, A₀.Accepts (Sum.inl p) β → tgt ⟨p, β⟩) :
    ∀ (q : P ⊕ X), Dom q → ∀ (w : List Γ), A₀.Accepts q w → Interp s tgt A₀ q w := by
  intro q hq w h
  cases q with
  | inl p => exact System.Reaches.leaf (hdenote p hq w h)
  | inr x => exact h

omit [DecidableEq P] [DecidableEq X] [DecidableEq Γ] in
theorem interp_final_base_dom {s : System P Γ} {tgt : Config P Γ → Prop}
    {A₀ : Automaton (P ⊕ X) Γ} {Dom : (P ⊕ X) → Prop}
    (hdenote : ∀ p : P, Dom (Sum.inl p) → ∀ β, A₀.Accepts (Sum.inl p) β → tgt ⟨p, β⟩)
    (hfin : ∀ q ∈ A₀.final, Dom q) : ∀ q ∈ A₀.final, Interp s tgt A₀ q [] := fun q hq =>
  interp_of_accepts_base_dom hdenote q (hfin q hq) [] (.nil hq)

omit [DecidableEq P] [DecidableEq X] [DecidableEq Γ] in
theorem edgeValid_base_dom {s : System P Γ} {tgt : Config P Γ → Prop}
    {A₀ : Automaton (P ⊕ X) Γ} {Dom : (P ⊕ X) → Prop} (hroot : NoRootTargets A₀)
    (hdenote : ∀ p : P, Dom (Sum.inl p) → ∀ β, A₀.Accepts (Sum.inl p) β → tgt ⟨p, β⟩)
    (hsrc : ∀ e ∈ A₀.edges, Dom e.source) {e : Edge (P ⊕ X) Γ} (he : e ∈ A₀.edges) :
    EdgeValid s tgt A₀ e := by
  intro rest hobl
  refine interp_of_accepts_base_dom hdenote _ (hsrc e he) _
    (.cons e he rfl rfl fun t ht => ?_)
  obtain ⟨x, hx⟩ := hroot e he t ht
  subst hx
  exact hobl _ ht

theorem edgeValid_saturate_dom {states : List (P ⊕ X)} {letters : List Γ} {s : System P Γ}
    {tgt : Config P Γ → Prop} {A₀ : Automaton (P ⊕ X) Γ} {Dom : (P ⊕ X) → Prop}
    (hroot : NoRootTargets A₀)
    (hdenote : ∀ p : P, Dom (Sum.inl p) → ∀ β, A₀.Accepts (Sum.inl p) β → tgt ⟨p, β⟩)
    (hsrc : ∀ e ∈ A₀.edges, Dom e.source)
    (hA : ∀ e ∈ A₀.edges, e ∈ candidateEdges states letters)
    (hsource : ∀ r ∈ s.rules, (Sum.inl r.source : P ⊕ X) ∈ states)
    (hpop : ∀ r ∈ s.rules, r.pop ∈ letters)
    (hroots : ∀ r ∈ s.rules, ∀ tg ∈ r.targets, (Sum.inl tg.location : P ⊕ X) ∈ states) :
    ∀ (n : Nat), ∀ e ∈ (saturate states s A₀ n).edges, EdgeValid s tgt A₀ e := by
  intro n
  induction n with
  | zero => exact fun e he => edgeValid_base_dom hroot hdenote hsrc he
  | succ n ih =>
    exact edgeValid_satStep (targets_states_saturate hA hsource hpop n) hroots ih

/-- **Soundness, relativized to a domain of states.** -/
theorem reaches_of_accepts_dom {states : List (P ⊕ X)} {letters : List Γ} {s : System P Γ}
    {tgt : Config P Γ → Prop} {A₀ : Automaton (P ⊕ X) Γ} {Dom : (P ⊕ X) → Prop}
    (hroot : NoRootTargets A₀)
    (hdenote : ∀ p : P, Dom (Sum.inl p) → ∀ β, A₀.Accepts (Sum.inl p) β → tgt ⟨p, β⟩)
    (hsrc : ∀ e ∈ A₀.edges, Dom e.source) (hfin : ∀ q ∈ A₀.final, Dom q)
    (hA : ∀ e ∈ A₀.edges, e ∈ candidateEdges states letters)
    (hsource : ∀ r ∈ s.rules, (Sum.inl r.source : P ⊕ X) ∈ states)
    (hpop : ∀ r ∈ s.rules, r.pop ∈ letters)
    (hroots : ∀ r ∈ s.rules, ∀ tg ∈ r.targets, (Sum.inl tg.location : P ⊕ X) ∈ states)
    (n : Nat) {c : Config P Γ} (h : configSet (saturate states s A₀ n) c) :
    s.Reaches tgt c := by
  have hfinal : ∀ q ∈ (saturate states s A₀ n).final, Interp s tgt A₀ q [] := by
    rw [final_saturate n]
    exact interp_final_base_dom hdenote hfin
  exact interp_of_accepts
    (edgeValid_saturate_dom (letters := letters) hroot hdenote hsrc hA hsource hpop hroots n)
    hfinal h

/-- **The relativized decision procedure.** -/
theorem reaches_iff_acceptsCheck_dom {states : List (P ⊕ X)} {letters : List Γ}
    {s : System P Γ} {tgt : Config P Γ → Prop} {A₀ : Automaton (P ⊕ X) Γ}
    {Dom : (P ⊕ X) → Prop} (hnodup : A₀.edges.Nodup) (hroot : NoRootTargets A₀)
    (hdenote : ∀ p : P, Dom (Sum.inl p) → ∀ β, A₀.Accepts (Sum.inl p) β → tgt ⟨p, β⟩)
    (hdenote' : ∀ c, Dom (Sum.inl c.location) → tgt c → configSet A₀ c)
    (hsrc : ∀ e ∈ A₀.edges, Dom e.source) (hfin : ∀ q ∈ A₀.final, Dom q)
    (hA : ∀ e ∈ A₀.edges, e ∈ candidateEdges states letters)
    (hsource : ∀ r ∈ s.rules, (Sum.inl r.source : P ⊕ X) ∈ states)
    (hpop : ∀ r ∈ s.rules, r.pop ∈ letters)
    (hroots : ∀ r ∈ s.rules, ∀ tg ∈ r.targets, (Sum.inl tg.location : P ⊕ X) ∈ states)
    (hdomRule : ∀ r ∈ s.rules, ∀ tg ∈ r.targets, Dom (Sum.inl (Target.location tg)))
    {n : Nat} (hn : states.length * (letters.length * 2 ^ states.length) ≤ n)
    {c : Config P Γ} (hc : Dom (Sum.inl c.location)) :
    acceptsCheck (saturate states s A₀ n) (Sum.inl c.location) c.stack = true ↔
      s.Reaches tgt c := by
  rw [acceptsCheck_eq_true_iff]
  refine ⟨reaches_of_accepts_dom (letters := letters) hroot hdenote hsrc hfin hA hsource
    hpop hroots n, fun h => ?_⟩
  exact accepts_of_reaches_dom
    (satClosed_saturate_of_le (letters := letters) hnodup hA hsource hpop hroots hn)
    (edges_subset_saturate n) (by rw [final_saturate n]; exact fun q hq => hq) hdenote'
    hdomRule h hc

/-! ### The decision procedure -/

/-- **Reachability is exactly acceptance by the saturated automaton**, at any round at or
past the candidate count. -/
theorem reaches_iff_configSet_saturate {states : List (P ⊕ X)} {letters : List Γ}
    {s : System P Γ} {tgt : Config P Γ → Prop} {A₀ : Automaton (P ⊕ X) Γ}
    (hnodup : A₀.edges.Nodup) (hroot : NoRootTargets A₀)
    (hdenote : ∀ c, configSet A₀ c → tgt c) (hdenote' : ∀ c, tgt c → configSet A₀ c)
    (hA : ∀ e ∈ A₀.edges, e ∈ candidateEdges states letters)
    (hsource : ∀ r ∈ s.rules, (Sum.inl r.source : P ⊕ X) ∈ states)
    (hpop : ∀ r ∈ s.rules, r.pop ∈ letters)
    (hroots : ∀ r ∈ s.rules, ∀ tg ∈ r.targets, (Sum.inl tg.location : P ⊕ X) ∈ states)
    {n : Nat} (hn : states.length * (letters.length * 2 ^ states.length) ≤ n)
    {c : Config P Γ} :
    configSet (saturate states s A₀ n) c ↔ s.Reaches tgt c := by
  refine ⟨reaches_of_accepts (letters := letters) hroot hdenote hA hsource hpop hroots n,
    fun h => ?_⟩
  exact accepts_of_reaches
    (satClosed_saturate_of_le (letters := letters) hnodup hA hsource hpop hroots hn)
    (edges_subset_saturate n) (by rw [final_saturate n]; exact fun q hq => hq) hdenote' h

/-- **The executable decision procedure.** The Boolean check on the saturated automaton
decides whether the system reaches the target set. -/
theorem reaches_iff_acceptsCheck {states : List (P ⊕ X)} {letters : List Γ}
    {s : System P Γ} {tgt : Config P Γ → Prop} {A₀ : Automaton (P ⊕ X) Γ}
    (hnodup : A₀.edges.Nodup) (hroot : NoRootTargets A₀)
    (hdenote : ∀ c, configSet A₀ c → tgt c) (hdenote' : ∀ c, tgt c → configSet A₀ c)
    (hA : ∀ e ∈ A₀.edges, e ∈ candidateEdges states letters)
    (hsource : ∀ r ∈ s.rules, (Sum.inl r.source : P ⊕ X) ∈ states)
    (hpop : ∀ r ∈ s.rules, r.pop ∈ letters)
    (hroots : ∀ r ∈ s.rules, ∀ tg ∈ r.targets, (Sum.inl tg.location : P ⊕ X) ∈ states)
    {n : Nat} (hn : states.length * (letters.length * 2 ^ states.length) ≤ n)
    {c : Config P Γ} :
    acceptsCheck (saturate states s A₀ n) (Sum.inl c.location) c.stack = true ↔
      s.Reaches tgt c := by
  rw [acceptsCheck_eq_true_iff]
  exact reaches_iff_configSet_saturate (letters := letters) hnodup hroot hdenote hdenote'
    hA hsource hpop hroots hn

/-- **The relativized decision procedure, from a stability check.** The round bound is
astronomically large, so this form takes instead a check that one more round adds nothing,
which is decidable for a concrete machine. -/
theorem reaches_iff_acceptsCheck_dom_of_stable {states : List (P ⊕ X)} {letters : List Γ}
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
    {n : Nat}
    (hstable : ∀ e ∈ (satStep states s (saturate states s A₀ n)).edges,
      e ∈ (saturate states s A₀ n).edges)
    {c : Config P Γ} (hc : Dom (Sum.inl c.location)) :
    acceptsCheck (saturate states s A₀ n) (Sum.inl c.location) c.stack = true ↔
      s.Reaches tgt c := by
  rw [acceptsCheck_eq_true_iff]
  refine ⟨reaches_of_accepts_dom (letters := letters) hroot hdenote hsrc hfin hA hsource
    hpop hroots n, fun h => ?_⟩
  exact accepts_of_reaches_dom
    (satClosed_of_satStep_subset (targets_states_saturate hA hsource hpop n) hroots hstable)
    (edges_subset_saturate n) (by rw [final_saturate n]; exact fun q hq => hq) hdenote'
    hdomRule h hc

end Rounds

end Soundness

end Silmaril.Proofs.Computability.Pds.Saturation
