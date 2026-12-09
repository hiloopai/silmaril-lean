module

public import Silmaril.Computability.Pds.Bridge.Defs
public import Silmaril.Proofs.Computability.Pds.Reduction
public import Silmaril.Proofs.Computability.Pds.Saturation

public section

namespace Silmaril.Proofs.Computability.Pds.Bridge

open Silmaril.Computability.Pushdown
open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Saturation
open Silmaril.Computability.Pds.Bridge

variable {Q T Γ : Type}

/-! ## Control states of the machine -/

theorem start_mem_controlStates {m : Alternating.Machine Q T Γ} :
    m.start ∈ m.controlStates := by
  simp [Alternating.Machine.controlStates]

theorem universal_source_mem_controlStates {m : Alternating.Machine Q T Γ}
    {g : Alternating.Universal Q T Γ} (hg : g ∈ m.universal) :
    g.source ∈ m.controlStates :=
  List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨g, hg, rfl⟩))

theorem source_mem_controlStates {m : Alternating.Machine Q T Γ} {t : Transition Q T Γ}
    (ht : t ∈ m.transitions) : t.source ∈ m.controlStates :=
  List.mem_append_right _ (List.mem_flatMap.2 ⟨t, ht, by simp⟩)

theorem target_mem_controlStates {m : Alternating.Machine Q T Γ} {t : Transition Q T Γ}
    (ht : t ∈ m.transitions) : t.target ∈ m.controlStates :=
  List.mem_append_right _ (List.mem_flatMap.2 ⟨t, ht, by simp⟩)

/-! ## The solver's states -/

theorem mem_solverStates_inl_iff {m : Alternating.Machine Q T Γ} {w : List T}
    {q : Q} {i : Nat} :
    (Sum.inl (q, i) : (Q × Nat) ⊕ Unit) ∈ solverStates m w ↔
      q ∈ m.controlStates ∧ i ≤ w.length := by
  simp only [solverStates, List.mem_cons, List.mem_flatMap, List.mem_map, List.mem_range,
    reduceCtorEq, false_or, Sum.inl.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨q', hq', i', hi', rfl, rfl⟩
    exact ⟨hq', by omega⟩
  · rintro ⟨hq, hi⟩
    exact ⟨q, hq, i, by omega, rfl, rfl⟩

theorem inr_mem_solverStates {m : Alternating.Machine Q T Γ} {w : List T} :
    (Sum.inr () : (Q × Nat) ⊕ Unit) ∈ solverStates m w := by simp [solverStates]

/-! ## The target automaton -/

section Target

variable [DecidableEq Q] [DecidableEq T] [DecidableEq Γ]

omit [DecidableEq T] in
theorem mem_edges_targetAutomatonOf_iff {letters : List Γ}
    {nilRoots anyRoots : List (Q × Nat)} {e : Edge ((Q × Nat) ⊕ Unit) Γ} :
    e ∈ (targetAutomatonOf letters nilRoots anyRoots).edges ↔
      (∃ γ ∈ letters, e = ⟨Sum.inr (), γ, [Sum.inr ()]⟩) ∨
        ∃ r ∈ anyRoots, ∃ γ ∈ letters, e = ⟨Sum.inl r, γ, [Sum.inr ()]⟩ := by
  simp only [targetAutomatonOf, List.mem_dedup, List.mem_append, List.mem_map,
    List.mem_flatMap]
  constructor
  · rintro (⟨γ, hγ, rfl⟩ | ⟨r, hr, γ, hγ, rfl⟩)
    · exact Or.inl ⟨γ, hγ, rfl⟩
    · exact Or.inr ⟨r, hr, γ, hγ, rfl⟩
  · rintro (⟨γ, hγ, rfl⟩ | ⟨r, hr, γ, hγ, rfl⟩)
    · exact Or.inl ⟨γ, hγ, rfl⟩
    · exact Or.inr ⟨r, hr, γ, hγ, rfl⟩

omit [DecidableEq T] in
theorem edges_nodup_targetAutomatonOf {letters : List Γ}
    {nilRoots anyRoots : List (Q × Nat)} :
    (targetAutomatonOf letters nilRoots anyRoots).edges.Nodup := List.nodup_dedup _

omit [DecidableEq T] in
/-- Every obligation of the target automaton is the auxiliary state, so no edge leads into a
control root. -/
theorem noRootTargets_targetAutomatonOf {letters : List Γ}
    {nilRoots anyRoots : List (Q × Nat)} :
    NoRootTargets (targetAutomatonOf letters nilRoots anyRoots) := by
  intro e he t ht
  rcases mem_edges_targetAutomatonOf_iff.1 he with ⟨γ, -, rfl⟩ | ⟨r, -, γ, -, rfl⟩ <;>
    exact ⟨(), by simpa using ht⟩

omit [DecidableEq T] in
theorem mem_final_targetAutomatonOf_iff {letters : List Γ}
    {nilRoots anyRoots : List (Q × Nat)} {x : (Q × Nat) ⊕ Unit} :
    x ∈ (targetAutomatonOf letters nilRoots anyRoots).final ↔
      x = Sum.inr () ∨ ∃ r, (r ∈ nilRoots ∨ r ∈ anyRoots) ∧ x = Sum.inl r := by
  simp only [targetAutomatonOf, List.mem_cons, List.mem_map, List.mem_append]
  constructor
  · rintro (rfl | ⟨r, hr, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨r, hr, rfl⟩
  · rintro (rfl | ⟨r, hr, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨r, hr, rfl⟩

omit [DecidableEq T] in
/-- **The auxiliary state accepts every word**, provided the letters cover the alphabet. -/
theorem accepts_inr {letters : List Γ} {nilRoots anyRoots : List (Q × Nat)}
    (hletters : ∀ γ : Γ, γ ∈ letters) :
    ∀ β : List Γ, (targetAutomatonOf letters nilRoots anyRoots).Accepts (Sum.inr ()) β := by
  intro β
  induction β with
  | nil => exact .nil (by simp [targetAutomatonOf])
  | cons γ β ih =>
    refine .cons ⟨Sum.inr (), γ, [Sum.inr ()]⟩
      (mem_edges_targetAutomatonOf_iff.2 (Or.inl ⟨γ, hletters γ, rfl⟩)) rfl rfl ?_
    intro t ht
    obtain rfl : t = Sum.inr () := by simpa using ht
    exact ih

omit [DecidableEq T] in
/-- **The denotation of the target automaton at a root**: a `nilRoots` root accepts exactly
the empty stack, an `anyRoots` root accepts every stack, and no other root accepts
anything. -/
theorem accepts_inl_iff {letters : List Γ} {nilRoots anyRoots : List (Q × Nat)}
    (hletters : ∀ γ : Γ, γ ∈ letters) {r : Q × Nat} {β : List Γ} :
    (targetAutomatonOf letters nilRoots anyRoots).Accepts (Sum.inl r) β ↔
      (r ∈ nilRoots ∧ β = []) ∨ r ∈ anyRoots := by
  constructor
  · intro h
    cases β with
    | nil =>
      rcases mem_final_targetAutomatonOf_iff.1 (Automaton.accepts_nil_iff.1 h) with
        h' | ⟨r', hr', h'⟩
      · simp at h'
      · rw [Sum.inl.injEq] at h'
        subst h'
        rcases hr' with hr' | hr'
        · exact Or.inl ⟨hr', rfl⟩
        · exact Or.inr hr'
    | cons γ β =>
      obtain ⟨e, he, hsource, -, -⟩ := Automaton.accepts_cons_iff.1 h
      rcases mem_edges_targetAutomatonOf_iff.1 he with ⟨γ', -, rfl⟩ | ⟨r', hr', γ', -, rfl⟩
      · simp at hsource
      · rw [show (⟨Sum.inl r', γ', [Sum.inr ()]⟩ :
            Edge ((Q × Nat) ⊕ Unit) Γ).source = Sum.inl r' from rfl,
          Sum.inl.injEq] at hsource
        subst hsource
        exact Or.inr hr'
  · rintro (⟨hr, rfl⟩ | hr)
    · exact .nil (mem_final_targetAutomatonOf_iff.2 (Or.inr ⟨r, Or.inl hr, rfl⟩))
    · cases β with
      | nil => exact .nil (mem_final_targetAutomatonOf_iff.2 (Or.inr ⟨r, Or.inr hr, rfl⟩))
      | cons γ β =>
        refine .cons ⟨Sum.inl r, γ, [Sum.inr ()]⟩
          (mem_edges_targetAutomatonOf_iff.2 (Or.inr ⟨r, hr, γ, hletters γ, rfl⟩)) rfl rfl ?_
        intro t ht
        obtain rfl : t = Sum.inr () := by simpa using ht
        exact accepts_inr hletters β

/-! ## The covering hypotheses -/

omit [DecidableEq T] in
theorem source_mem_solverStates {m : Alternating.Machine Q T Γ} {w : List T}
    {letters : List Γ} {nilRoots anyRoots : List (Q × Nat)}
    (hany : ∀ r ∈ anyRoots, (Sum.inl r : (Q × Nat) ⊕ Unit) ∈ solverStates m w) :
    ∀ e ∈ (targetAutomatonOf letters nilRoots anyRoots).edges,
      e.source ∈ solverStates m w := by
  intro e he
  rcases mem_edges_targetAutomatonOf_iff.1 he with ⟨γ, -, rfl⟩ | ⟨r, hr, γ, -, rfl⟩
  · exact inr_mem_solverStates
  · exact hany r hr

omit [DecidableEq T] in
theorem final_mem_solverStates {m : Alternating.Machine Q T Γ} {w : List T}
    {letters : List Γ} {nilRoots anyRoots : List (Q × Nat)}
    (hnil : ∀ r ∈ nilRoots, (Sum.inl r : (Q × Nat) ⊕ Unit) ∈ solverStates m w)
    (hany : ∀ r ∈ anyRoots, (Sum.inl r : (Q × Nat) ⊕ Unit) ∈ solverStates m w) :
    ∀ x ∈ (targetAutomatonOf letters nilRoots anyRoots).final, x ∈ solverStates m w := by
  intro x hx
  rcases mem_final_targetAutomatonOf_iff.1 hx with rfl | ⟨r, hr, rfl⟩
  · exact inr_mem_solverStates
  · rcases hr with hr | hr
    · exact hnil r hr
    · exact hany r hr

omit [DecidableEq T] in
theorem edges_mem_candidateEdges {m : Alternating.Machine Q T Γ} {w : List T}
    {letters : List Γ} {nilRoots anyRoots : List (Q × Nat)}
    (hany : ∀ r ∈ anyRoots, (Sum.inl r : (Q × Nat) ⊕ Unit) ∈ solverStates m w) :
    ∀ e ∈ (targetAutomatonOf letters nilRoots anyRoots).edges,
      e ∈ candidateEdges (solverStates m w) letters := by
  intro e he
  have hsub : List.Sublist e.targets (solverStates m w) := by
    rcases mem_edges_targetAutomatonOf_iff.1 he with ⟨γ, -, rfl⟩ | ⟨r, -, γ, -, rfl⟩ <;>
      exact List.singleton_sublist.2 inr_mem_solverStates
  refine mem_candidateEdges (source_mem_solverStates hany e he) ?_ hsub
  rcases mem_edges_targetAutomatonOf_iff.1 he with ⟨γ, hγ, rfl⟩ | ⟨r, -, γ, hγ, rfl⟩ <;>
    exact hγ

/-! ## The reduction's rules stay in scope -/

theorem rule_source_mem_solverStates {m : Alternating.Machine Q T Γ} {w : List T} :
    ∀ r ∈ (ofMachine m w).rules,
      (Sum.inl r.source : (Q × Nat) ⊕ Unit) ∈ solverStates m w := by
  intro r hr
  obtain ⟨i, hi, hcase⟩ := mem_rules_iff.1 hr
  rcases hcase with ⟨t, ht, hrule⟩ | ⟨g, hg, hrule⟩
  · obtain ⟨γ, -, -, rfl⟩ := of_existRule?_eq_some hrule
    exact mem_solverStates_inl_iff.2
      ⟨source_mem_controlStates (Alternating.Machine.mem_transitions_of_mem_existential ht),
        hi⟩
  · obtain ⟨γ, -, -, rfl⟩ := of_groupRule?_eq_some hrule
    exact mem_solverStates_inl_iff.2 ⟨universal_source_mem_controlStates hg, hi⟩

theorem rule_target_mem_solverStates {m : Alternating.Machine Q T Γ} {w : List T} :
    ∀ r ∈ (ofMachine m w).rules, ∀ tg ∈ r.targets,
      (Sum.inl tg.location : (Q × Nat) ⊕ Unit) ∈ solverStates m w := by
  intro r hr tg htg
  obtain ⟨i, hi, hcase⟩ := mem_rules_iff.1 hr
  have hpos : tg.location.2 ≤ w.length := (position_le_of_mem_rules hr).2 tg htg
  rcases hcase with ⟨t, ht, hrule⟩ | ⟨g, hg, hrule⟩
  · obtain ⟨γ, -, -, rfl⟩ := of_existRule?_eq_some hrule
    obtain rfl : tg = targetAt i t := by simpa using htg
    exact mem_solverStates_inl_iff.2
      ⟨target_mem_controlStates (Alternating.Machine.mem_transitions_of_mem_existential ht),
        hpos⟩
  · obtain ⟨γ, -, hall, rfl⟩ := of_groupRule?_eq_some hrule
    obtain ⟨t, htm, rfl⟩ := List.mem_map.1 htg
    exact mem_solverStates_inl_iff.2
      ⟨target_mem_controlStates
        (Alternating.Machine.mem_transitions_of_mem_members hg htm), hpos⟩

theorem rule_pop_mem_letters {m : Alternating.Machine Q T Γ} {w : List T}
    {letters : List Γ} (hletters : ∀ γ : Γ, γ ∈ letters) :
    ∀ r ∈ (ofMachine m w).rules, r.pop ∈ letters := fun r _ => hletters r.pop

/-! ## The root lists, and what they characterize -/

omit [DecidableEq Q] [DecidableEq T] [DecidableEq Γ] in
theorem mem_endRoots_iff {m : Alternating.Machine Q T Γ} {w : List T} {r : Q × Nat} :
    r ∈ endRoots m w ↔ r.1 ∈ m.controlStates ∧ r.2 = w.length := by
  obtain ⟨q, i⟩ := r
  simp only [endRoots, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨q', hq', rfl, rfl⟩; exact ⟨hq', rfl⟩
  · rintro ⟨hq, rfl⟩; exact ⟨q, hq, rfl, rfl⟩

omit [DecidableEq T] [DecidableEq Γ] in
theorem mem_endRootsIn_iff {m : Alternating.Machine Q T Γ} {w : List T} {F : List Q}
    {r : Q × Nat} :
    r ∈ endRootsIn m w F ↔ r.1 ∈ m.controlStates ∧ r.1 ∈ F ∧ r.2 = w.length := by
  obtain ⟨q, i⟩ := r
  simp only [endRootsIn, List.mem_map, List.mem_filter, Prod.mk.injEq, decide_eq_true_eq]
  constructor
  · rintro ⟨q', ⟨hq', hF⟩, rfl, rfl⟩; exact ⟨hq', hF, rfl⟩
  · rintro ⟨hq, hF, rfl⟩; exact ⟨q, ⟨hq, hF⟩, rfl, rfl⟩

theorem mem_vacuousRoots_iff {m : Alternating.Machine Q T Γ} {w : List T} {r : Q × Nat} :
    r ∈ vacuousRoots m w ↔
      r.1 ∈ m.controlStates ∧
        (⟨r.1, []⟩ : Alternating.Universal Q T Γ) ∈ m.universal ∧ r.2 ≤ w.length := by
  obtain ⟨q, i⟩ := r
  simp only [vacuousRoots, List.mem_flatMap, List.mem_filter, List.mem_map, List.mem_range,
    Prod.mk.injEq, decide_eq_true_eq]
  constructor
  · rintro ⟨q', ⟨hq', hu⟩, i', hi', rfl, rfl⟩
    exact ⟨hq', hu, by omega⟩
  · rintro ⟨hq, hu, hi⟩
    exact ⟨q, ⟨hq, hu⟩, i, by omega, rfl, rfl⟩

omit [DecidableEq Q] [DecidableEq T] [DecidableEq Γ] in
theorem drop_eq_nil_iff_of_le {w : List T} {i : Nat} (hi : i ≤ w.length) :
    w.drop i = [] ↔ i = w.length := by
  rw [List.drop_eq_nil_iff]
  omega

omit [DecidableEq Q] [DecidableEq T] [DecidableEq Γ] in
theorem inl_mem_solverStates_of_mem_endRoots {m : Alternating.Machine Q T Γ} {w : List T}
    {r : Q × Nat} (hr : r ∈ endRoots m w) :
    (Sum.inl r : (Q × Nat) ⊕ Unit) ∈ solverStates m w := by
  obtain ⟨q, i⟩ := r
  obtain ⟨hq, rfl⟩ := mem_endRoots_iff.1 hr
  exact mem_solverStates_inl_iff.2 ⟨hq, le_rfl⟩

omit [DecidableEq T] [DecidableEq Γ] in
theorem inl_mem_solverStates_of_mem_endRootsIn {m : Alternating.Machine Q T Γ} {w : List T}
    {F : List Q} {r : Q × Nat} (hr : r ∈ endRootsIn m w F) :
    (Sum.inl r : (Q × Nat) ⊕ Unit) ∈ solverStates m w := by
  obtain ⟨q, i⟩ := r
  obtain ⟨hq, -, rfl⟩ := mem_endRootsIn_iff.1 hr
  exact mem_solverStates_inl_iff.2 ⟨hq, le_rfl⟩

theorem inl_mem_solverStates_of_mem_vacuousRoots {m : Alternating.Machine Q T Γ}
    {w : List T} {r : Q × Nat} (hr : r ∈ vacuousRoots m w) :
    (Sum.inl r : (Q × Nat) ⊕ Unit) ∈ solverStates m w := by
  obtain ⟨hq, -, hi⟩ := mem_vacuousRoots_iff.1 hr
  exact mem_solverStates_inl_iff.2 ⟨hq, hi⟩

/-! ## The three characterizations -/

theorem char_emptyStack {m : Alternating.Machine Q T Γ} {w : List T} (r : Q × Nat)
    (hr : (Sum.inl r : (Q × Nat) ⊕ Unit) ∈ solverStates m w) (β : List Γ) :
    ((r ∈ endRoots m w ∧ β = []) ∨ r ∈ vacuousRoots m w) ↔
      target m w Config.EmptyStack ⟨r, β⟩ := by
  obtain ⟨q, i⟩ := r
  obtain ⟨hq, hi⟩ := mem_solverStates_inl_iff.1 hr
  simp only [target, Config.EmptyStack, Config.Read, mem_endRoots_iff,
    mem_vacuousRoots_iff, drop_eq_nil_iff_of_le hi, hq, hi, true_and, and_true]

theorem char_finalState {m : Alternating.Machine Q T Γ} {w : List T} {F : List Q}
    (r : Q × Nat) (hr : (Sum.inl r : (Q × Nat) ⊕ Unit) ∈ solverStates m w) (β : List Γ) :
    ((r ∈ ([] : List (Q × Nat)) ∧ β = []) ∨ r ∈ endRootsIn m w F ++ vacuousRoots m w) ↔
      target m w (Config.FinalState {q | q ∈ F}) ⟨r, β⟩ := by
  obtain ⟨q, i⟩ := r
  obtain ⟨hq, hi⟩ := mem_solverStates_inl_iff.1 hr
  simp only [target, Config.FinalState, Config.Read, List.not_mem_nil, false_and, false_or,
    List.mem_append, mem_endRootsIn_iff, mem_vacuousRoots_iff, drop_eq_nil_iff_of_le hi,
    hq, hi, true_and, and_true, Set.mem_ofPred_eq]
  tauto

theorem char_finalStateEmptyStack {m : Alternating.Machine Q T Γ} {w : List T} {F : List Q}
    (r : Q × Nat) (hr : (Sum.inl r : (Q × Nat) ⊕ Unit) ∈ solverStates m w) (β : List Γ) :
    ((r ∈ endRootsIn m w F ∧ β = []) ∨ r ∈ vacuousRoots m w) ↔
      target m w (Config.FinalStateEmptyStack {q | q ∈ F}) ⟨r, β⟩ := by
  obtain ⟨q, i⟩ := r
  obtain ⟨hq, hi⟩ := mem_solverStates_inl_iff.1 hr
  simp only [target, Config.FinalStateEmptyStack, Config.Read, mem_endRootsIn_iff,
    mem_vacuousRoots_iff, drop_eq_nil_iff_of_le hi, hq, hi, true_and, and_true,
    Set.mem_ofPred_eq]
  tauto

/-! ## The generic bridge -/

/-- From a characterization of the reduction's target set by a pair of root lists, the
decision procedure on the compiled target automaton decides acceptance of the fixed word. -/
theorem acceptsWith_iff_decideAccepts_of_stable {m : Alternating.Machine Q T Γ}
    {w : List T} {letters : List Γ} {nilRoots anyRoots : List (Q × Nat)}
    {accept : Config Q T Γ → Prop} (hpop : PopsOne m)
    (hletters : ∀ γ : Γ, γ ∈ letters)
    (hnil : ∀ r ∈ nilRoots, (Sum.inl r : (Q × Nat) ⊕ Unit) ∈ solverStates m w)
    (hany : ∀ r ∈ anyRoots, (Sum.inl r : (Q × Nat) ⊕ Unit) ∈ solverStates m w)
    (hchar : ∀ r : Q × Nat, (Sum.inl r : (Q × Nat) ⊕ Unit) ∈ solverStates m w →
      ∀ β : List Γ,
        (((r ∈ nilRoots ∧ β = []) ∨ r ∈ anyRoots) ↔ target m w accept ⟨r, β⟩))
    {n : Nat} (hstable : Stable m w (targetAutomatonOf letters nilRoots anyRoots) n) :
    decideAccepts m w (targetAutomatonOf letters nilRoots anyRoots) n = true ↔
      m.AcceptsWith accept w := by
  have hdenote : ∀ p : Q × Nat, (Sum.inl p : (Q × Nat) ⊕ Unit) ∈ solverStates m w →
      ∀ β, (targetAutomatonOf letters nilRoots anyRoots).Accepts (Sum.inl p) β →
        target m w accept ⟨p, β⟩ := fun p hp β hacc =>
    (hchar p hp β).1 ((accepts_inl_iff hletters).1 hacc)
  have hdenote' : ∀ c : Config (Q × Nat) Γ,
      (Sum.inl c.location : (Q × Nat) ⊕ Unit) ∈ solverStates m w →
      target m w accept c → configSet (targetAutomatonOf letters nilRoots anyRoots) c :=
    fun c hc htgt => (accepts_inl_iff hletters).2 ((hchar c.location hc c.stack).2 htgt)
  have hstart : (Sum.inl (configAt m.start 0 m.initialStack).location :
      (Q × Nat) ⊕ Unit) ∈ solverStates m w :=
    mem_solverStates_inl_iff.2 ⟨start_mem_controlStates, Nat.zero_le _⟩
  have key := Saturation.reaches_iff_acceptsCheck_dom_of_stable
    (letters := letters) (Dom := fun x => x ∈ solverStates m w)
    noRootTargets_targetAutomatonOf hdenote hdenote' (source_mem_solverStates hany)
    (final_mem_solverStates hnil hany) (edges_mem_candidateEdges hany)
    rule_source_mem_solverStates (rule_pop_mem_letters hletters)
    rule_target_mem_solverStates rule_target_mem_solverStates hstable hstart
  exact key.trans (reaches_iff_acceptsWith hpop)

/-- The same at the round bound, with no stability witness. -/
theorem acceptsWith_iff_decideAccepts_of_bound {m : Alternating.Machine Q T Γ}
    {w : List T} {letters : List Γ} {nilRoots anyRoots : List (Q × Nat)}
    {accept : Config Q T Γ → Prop} (hpop : PopsOne m)
    (hletters : ∀ γ : Γ, γ ∈ letters)
    (hnil : ∀ r ∈ nilRoots, (Sum.inl r : (Q × Nat) ⊕ Unit) ∈ solverStates m w)
    (hany : ∀ r ∈ anyRoots, (Sum.inl r : (Q × Nat) ⊕ Unit) ∈ solverStates m w)
    (hchar : ∀ r : Q × Nat, (Sum.inl r : (Q × Nat) ⊕ Unit) ∈ solverStates m w →
      ∀ β : List Γ,
        (((r ∈ nilRoots ∧ β = []) ∨ r ∈ anyRoots) ↔ target m w accept ⟨r, β⟩))
    {n : Nat}
    (hn : (solverStates m w).length *
      (letters.length * 2 ^ (solverStates m w).length) ≤ n) :
    decideAccepts m w (targetAutomatonOf letters nilRoots anyRoots) n = true ↔
      m.AcceptsWith accept w := by
  have hdenote : ∀ p : Q × Nat, (Sum.inl p : (Q × Nat) ⊕ Unit) ∈ solverStates m w →
      ∀ β, (targetAutomatonOf letters nilRoots anyRoots).Accepts (Sum.inl p) β →
        target m w accept ⟨p, β⟩ := fun p hp β hacc =>
    (hchar p hp β).1 ((accepts_inl_iff hletters).1 hacc)
  have hdenote' : ∀ c : Config (Q × Nat) Γ,
      (Sum.inl c.location : (Q × Nat) ⊕ Unit) ∈ solverStates m w →
      target m w accept c → configSet (targetAutomatonOf letters nilRoots anyRoots) c :=
    fun c hc htgt => (accepts_inl_iff hletters).2 ((hchar c.location hc c.stack).2 htgt)
  have hstart : (Sum.inl (configAt m.start 0 m.initialStack).location :
      (Q × Nat) ⊕ Unit) ∈ solverStates m w :=
    mem_solverStates_inl_iff.2 ⟨start_mem_controlStates, Nat.zero_le _⟩
  have key := Saturation.reaches_iff_acceptsCheck_dom
    (letters := letters) (Dom := fun x => x ∈ solverStates m w)
    edges_nodup_targetAutomatonOf noRootTargets_targetAutomatonOf hdenote hdenote'
    (source_mem_solverStates hany) (final_mem_solverStates hnil hany)
    (edges_mem_candidateEdges hany) rule_source_mem_solverStates
    (rule_pop_mem_letters hletters) rule_target_mem_solverStates
    rule_target_mem_solverStates hn hstart
  exact key.trans (reaches_iff_acceptsWith hpop)

/-! ## The generic bridge, on the optimized path

The same hypotheses and the same conclusion, with the fast solver in place of the
specification one: the optimized round iterated with an early stop, and the tabulated
acceptance check. The denotation and covering hypotheses are reused verbatim — the
relativization predicate is again membership in `solverStates m w`, which is also exactly
what the tabulated check needs of the queried state. -/

theorem acceptsWith_iff_decideAcceptsFast_of_stable {m : Alternating.Machine Q T Γ}
    {w : List T} {letters : List Γ} {nilRoots anyRoots : List (Q × Nat)}
    {accept : Config Q T Γ → Prop} (hpop : PopsOne m)
    (hletters : ∀ γ : Γ, γ ∈ letters)
    (hnil : ∀ r ∈ nilRoots, (Sum.inl r : (Q × Nat) ⊕ Unit) ∈ solverStates m w)
    (hany : ∀ r ∈ anyRoots, (Sum.inl r : (Q × Nat) ⊕ Unit) ∈ solverStates m w)
    (hchar : ∀ r : Q × Nat, (Sum.inl r : (Q × Nat) ⊕ Unit) ∈ solverStates m w →
      ∀ β : List Γ,
        (((r ∈ nilRoots ∧ β = []) ∨ r ∈ anyRoots) ↔ target m w accept ⟨r, β⟩))
    {fuel : Nat}
    (hstable : StableFast m w (targetAutomatonOf letters nilRoots anyRoots) fuel) :
    decideAcceptsFast m w (targetAutomatonOf letters nilRoots anyRoots) fuel = true ↔
      m.AcceptsWith accept w := by
  have hdenote : ∀ p : Q × Nat, (Sum.inl p : (Q × Nat) ⊕ Unit) ∈ solverStates m w →
      ∀ β, (targetAutomatonOf letters nilRoots anyRoots).Accepts (Sum.inl p) β →
        target m w accept ⟨p, β⟩ := fun p hp β hacc =>
    (hchar p hp β).1 ((accepts_inl_iff hletters).1 hacc)
  have hdenote' : ∀ c : Config (Q × Nat) Γ,
      (Sum.inl c.location : (Q × Nat) ⊕ Unit) ∈ solverStates m w →
      target m w accept c → configSet (targetAutomatonOf letters nilRoots anyRoots) c :=
    fun c hc htgt => (accepts_inl_iff hletters).2 ((hchar c.location hc c.stack).2 htgt)
  have hstart : (Sum.inl (configAt m.start 0 m.initialStack).location :
      (Q × Nat) ⊕ Unit) ∈ solverStates m w :=
    mem_solverStates_inl_iff.2 ⟨start_mem_controlStates, Nat.zero_le _⟩
  have key := Solver.reaches_iff_acceptsCheckDp_fix_dom
    (letters := letters) (Dom := fun x => x ∈ solverStates m w)
    noRootTargets_targetAutomatonOf hdenote hdenote' (source_mem_solverStates hany)
    (final_mem_solverStates hnil hany) (edges_mem_candidateEdges hany)
    rule_source_mem_solverStates (rule_pop_mem_letters hletters)
    rule_target_mem_solverStates rule_target_mem_solverStates hstable hstart hstart
  exact key.trans (reaches_iff_acceptsWith hpop)

/-- The same at the fuel the loop provably never exhausts, with no stability witness. -/
theorem acceptsWith_iff_decideAcceptsFast_of_fuel {m : Alternating.Machine Q T Γ}
    {w : List T} {letters : List Γ} {nilRoots anyRoots : List (Q × Nat)}
    {accept : Config Q T Γ → Prop} (hpop : PopsOne m)
    (hletters : ∀ γ : Γ, γ ∈ letters)
    (hnil : ∀ r ∈ nilRoots, (Sum.inl r : (Q × Nat) ⊕ Unit) ∈ solverStates m w)
    (hany : ∀ r ∈ anyRoots, (Sum.inl r : (Q × Nat) ⊕ Unit) ∈ solverStates m w)
    (hchar : ∀ r : Q × Nat, (Sum.inl r : (Q × Nat) ⊕ Unit) ∈ solverStates m w →
      ∀ β : List Γ,
        (((r ∈ nilRoots ∧ β = []) ∨ r ∈ anyRoots) ↔ target m w accept ⟨r, β⟩)) :
    decideAcceptsFast m w (targetAutomatonOf letters nilRoots anyRoots)
        (fastFuel m w letters) = true ↔
      m.AcceptsWith accept w :=
  acceptsWith_iff_decideAcceptsFast_of_stable hpop hletters hnil hany hchar
    (Solver.satStableDp_saturateFix_fixFuel (letters := letters)
      edges_nodup_targetAutomatonOf (edges_mem_candidateEdges hany)
      rule_source_mem_solverStates (rule_pop_mem_letters hletters))

/-! ## The three modes -/

theorem acceptsWith_iff_decideEmptyStack {m : Alternating.Machine Q T Γ} {w : List T}
    {letters : List Γ} (hpop : PopsOne m) (hletters : ∀ γ : Γ, γ ∈ letters) {n : Nat}
    (hstable : Stable m w (targetEmptyStack m w letters) n) :
    decideEmptyStack m w letters n = true ↔ m.AcceptsWith Config.EmptyStack w :=
  acceptsWith_iff_decideAccepts_of_stable hpop hletters
    (fun _ hr => inl_mem_solverStates_of_mem_endRoots hr)
    (fun _ hr => inl_mem_solverStates_of_mem_vacuousRoots hr) char_emptyStack hstable

theorem acceptsWith_iff_decideFinalState {m : Alternating.Machine Q T Γ} {w : List T}
    {letters : List Γ} {F : List Q} (hpop : PopsOne m) (hletters : ∀ γ : Γ, γ ∈ letters)
    {n : Nat} (hstable : Stable m w (targetFinalState m w letters F) n) :
    decideFinalState m w letters F n = true ↔
      m.AcceptsWith (Config.FinalState {q | q ∈ F}) w :=
  acceptsWith_iff_decideAccepts_of_stable hpop hletters (fun _ hr => absurd hr (by simp))
    (fun r hr => by
      rcases List.mem_append.1 hr with hr | hr
      · exact inl_mem_solverStates_of_mem_endRootsIn hr
      · exact inl_mem_solverStates_of_mem_vacuousRoots hr)
    char_finalState hstable

theorem acceptsWith_iff_decideFinalStateEmptyStack {m : Alternating.Machine Q T Γ}
    {w : List T} {letters : List Γ} {F : List Q} (hpop : PopsOne m)
    (hletters : ∀ γ : Γ, γ ∈ letters) {n : Nat}
    (hstable : Stable m w (targetFinalStateEmptyStack m w letters F) n) :
    decideFinalStateEmptyStack m w letters F n = true ↔
      m.AcceptsWith (Config.FinalStateEmptyStack {q | q ∈ F}) w :=
  acceptsWith_iff_decideAccepts_of_stable hpop hletters
    (fun _ hr => inl_mem_solverStates_of_mem_endRootsIn hr)
    (fun _ hr => inl_mem_solverStates_of_mem_vacuousRoots hr) char_finalStateEmptyStack
    hstable

/-! ## The three modes, on the optimized path -/

theorem acceptsWith_iff_decideEmptyStackFast {m : Alternating.Machine Q T Γ} {w : List T}
    {letters : List Γ} (hpop : PopsOne m) (hletters : ∀ γ : Γ, γ ∈ letters) {fuel : Nat}
    (hstable : StableFast m w (targetEmptyStack m w letters) fuel) :
    decideEmptyStackFast m w letters fuel = true ↔ m.AcceptsWith Config.EmptyStack w :=
  acceptsWith_iff_decideAcceptsFast_of_stable hpop hletters
    (fun _ hr => inl_mem_solverStates_of_mem_endRoots hr)
    (fun _ hr => inl_mem_solverStates_of_mem_vacuousRoots hr) char_emptyStack hstable

theorem acceptsWith_iff_decideFinalStateFast {m : Alternating.Machine Q T Γ} {w : List T}
    {letters : List Γ} {F : List Q} (hpop : PopsOne m) (hletters : ∀ γ : Γ, γ ∈ letters)
    {fuel : Nat} (hstable : StableFast m w (targetFinalState m w letters F) fuel) :
    decideFinalStateFast m w letters F fuel = true ↔
      m.AcceptsWith (Config.FinalState {q | q ∈ F}) w :=
  acceptsWith_iff_decideAcceptsFast_of_stable hpop hletters (fun _ hr => absurd hr (by simp))
    (fun r hr => by
      rcases List.mem_append.1 hr with hr | hr
      · exact inl_mem_solverStates_of_mem_endRootsIn hr
      · exact inl_mem_solverStates_of_mem_vacuousRoots hr)
    char_finalState hstable

theorem acceptsWith_iff_decideFinalStateEmptyStackFast {m : Alternating.Machine Q T Γ}
    {w : List T} {letters : List Γ} {F : List Q} (hpop : PopsOne m)
    (hletters : ∀ γ : Γ, γ ∈ letters) {fuel : Nat}
    (hstable : StableFast m w (targetFinalStateEmptyStack m w letters F) fuel) :
    decideFinalStateEmptyStackFast m w letters F fuel = true ↔
      m.AcceptsWith (Config.FinalStateEmptyStack {q | q ∈ F}) w :=
  acceptsWith_iff_decideAcceptsFast_of_stable hpop hletters
    (fun _ hr => inl_mem_solverStates_of_mem_endRootsIn hr)
    (fun _ hr => inl_mem_solverStates_of_mem_vacuousRoots hr) char_finalStateEmptyStack
    hstable

/-! ## The two solvers agree

Both decisions are equivalent to the same statement about the machine, so wherever both
stability checks hold they are the same Boolean. -/

theorem decideAcceptsFast_eq_decideAccepts {m : Alternating.Machine Q T Γ} {w : List T}
    {letters : List Γ} {nilRoots anyRoots : List (Q × Nat)}
    {accept : Config Q T Γ → Prop} (hpop : PopsOne m)
    (hletters : ∀ γ : Γ, γ ∈ letters)
    (hnil : ∀ r ∈ nilRoots, (Sum.inl r : (Q × Nat) ⊕ Unit) ∈ solverStates m w)
    (hany : ∀ r ∈ anyRoots, (Sum.inl r : (Q × Nat) ⊕ Unit) ∈ solverStates m w)
    (hchar : ∀ r : Q × Nat, (Sum.inl r : (Q × Nat) ⊕ Unit) ∈ solverStates m w →
      ∀ β : List Γ,
        (((r ∈ nilRoots ∧ β = []) ∨ r ∈ anyRoots) ↔ target m w accept ⟨r, β⟩))
    {n fuel : Nat} (hstable : Stable m w (targetAutomatonOf letters nilRoots anyRoots) n)
    (hstableFast : StableFast m w (targetAutomatonOf letters nilRoots anyRoots) fuel) :
    decideAcceptsFast m w (targetAutomatonOf letters nilRoots anyRoots) fuel =
      decideAccepts m w (targetAutomatonOf letters nilRoots anyRoots) n := by
  rw [Bool.eq_iff_iff,
    acceptsWith_iff_decideAcceptsFast_of_stable hpop hletters hnil hany hchar hstableFast]
  exact (acceptsWith_iff_decideAccepts_of_stable hpop hletters hnil hany hchar hstable).symm

end Target

end Silmaril.Proofs.Computability.Pds.Bridge
