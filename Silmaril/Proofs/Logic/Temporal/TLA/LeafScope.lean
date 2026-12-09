module

public import Silmaril.Logic.Temporal.TLA.LeafScope.Defs

public section

namespace Silmaril.Proofs.Logic.Temporal.TLA.LeafScope

open Silmaril.Logic.Temporal.TLA.LeafScope

theorem usable_only {cited : Bool} {retention : Retention} :
    usable true cited retention = true ↔ cited = true ∨ retention = .declaration := by
  cases cited <;> cases retention <;> simp [usable, Retention.keeps]

theorem names_hypothesis {theoremName owner label : String} {origin : Origin} :
    (Citation.hypothesis owner label).names theoremName origin = true ↔
      owner = theoremName ∧ origin = .hypothesis (some label) := by
  cases origin with
  | hypothesis hypothesisLabel =>
    simp only [Citation.names, citesHypothesis, Bool.and_eq_true, beq_iff_eq,
      Option.some.injEq, Origin.hypothesis.injEq]
    exact ⟨fun ⟨owned, labelled⟩ => ⟨owned.symm, labelled⟩,
      fun ⟨owned, labelled⟩ => ⟨owned.symm, labelled⟩⟩
  | domain | assumption _ | step _ _ | sufficient | assumed | condition _ _ | branch _ _
  | antecedent | had | namedHad _ _ | namedSufficient _ _ =>
    simp [Citation.names]

theorem names_assumption {theoremName name : String} {origin : Origin} :
    (Citation.assumption name).names theoremName origin = true ↔
      origin = .assumption (some name) := by
  cases origin <;> simp [Citation.names]

theorem names_step {theoremName : String} {level : Nat} {label : String} {origin : Origin} :
    (Citation.step level label).names theoremName origin = true ↔
      origin = .step level label := by
  cases origin with
  | step stepLevel stepLabel =>
    simp only [Citation.names, Bool.and_eq_true, beq_iff_eq, Origin.step.injEq]
    exact ⟨fun ⟨l, b⟩ => ⟨l.symm, b.symm⟩, fun ⟨l, b⟩ => ⟨l.symm, b.symm⟩⟩
  | domain | hypothesis _ | assumption _ | sufficient | assumed | condition _ _ | branch _ _
  | antecedent | had | namedHad _ _ | namedSufficient _ _ =>
    simp [Citation.names]

theorem names_condition {theoremName : String} {level : Nat} {label : String} {origin : Origin} :
    (Citation.condition level label).names theoremName origin = true ↔
      origin = .condition level label := by
  cases origin with
  | condition stepLevel stepLabel =>
    simp only [Citation.names, Bool.and_eq_true, beq_iff_eq, Origin.condition.injEq]
    exact ⟨fun ⟨l, b⟩ => ⟨l.symm, b.symm⟩, fun ⟨l, b⟩ => ⟨l.symm, b.symm⟩⟩
  | domain | hypothesis _ | assumption _ | step _ _ | sufficient | assumed | branch _ _
  | antecedent | had | namedHad _ _ | namedSufficient _ _ =>
    simp [Citation.names]

theorem names_branch {theoremName : String} {level : Nat} {label : String} {origin : Origin} :
    (Citation.branch level label).names theoremName origin = true ↔
      origin = .branch level label := by
  cases origin with
  | branch stepLevel stepLabel =>
    simp only [Citation.names, Bool.and_eq_true, beq_iff_eq, Origin.branch.injEq]
    exact ⟨fun ⟨l, b⟩ => ⟨l.symm, b.symm⟩, fun ⟨l, b⟩ => ⟨l.symm, b.symm⟩⟩
  | domain | hypothesis _ | assumption _ | step _ _ | sufficient | assumed | condition _ _
  | antecedent | had | namedHad _ _ | namedSufficient _ _ =>
    simp [Citation.names]

theorem names_namedHad {theoremName : String} {level : Nat} {label : String}
    {origin : Origin} :
    (Citation.namedHad level label).names theoremName origin = true ↔
      origin = .namedHad level label := by
  cases origin with
  | namedHad stepLevel stepLabel =>
    simp only [Citation.names, Bool.and_eq_true, beq_iff_eq, Origin.namedHad.injEq]
    exact ⟨fun ⟨l, b⟩ => ⟨l.symm, b.symm⟩, fun ⟨l, b⟩ => ⟨l.symm, b.symm⟩⟩
  | domain | hypothesis _ | assumption _ | step _ _ | sufficient | assumed | condition _ _
  | branch _ _ | antecedent | had | namedSufficient _ _ =>
    simp [Citation.names]

theorem names_namedSufficient {theoremName : String} {level : Nat} {label : String}
    {origin : Origin} :
    (Citation.namedSufficient level label).names theoremName origin = true ↔
      origin = .namedSufficient level label := by
  cases origin with
  | namedSufficient stepLevel stepLabel =>
    simp only [Citation.names, Bool.and_eq_true, beq_iff_eq, Origin.namedSufficient.injEq]
    exact ⟨fun ⟨l, b⟩ => ⟨l.symm, b.symm⟩, fun ⟨l, b⟩ => ⟨l.symm, b.symm⟩⟩
  | domain | hypothesis _ | assumption _ | step _ _ | sufficient | assumed | condition _ _
  | branch _ _ | antecedent | had | namedHad _ _ =>
    simp [Citation.names]

theorem retained_eq_some {policy : LeafPolicy} {origin : Origin} {citation : Citation}
    (h : policy.retained origin = some citation) :
    ∃ level label, origin = .namedHad level label ∧ policy.plainWith origin = true ∧
      citation = .namedHad level label := by
  cases origin with
  | namedHad level label =>
    simp only [LeafPolicy.retained] at h
    split at h
    · next plain => exact ⟨level, label, rfl, plain, (Option.some.inj h).symm⟩
    · exact nomatch h
  | domain | hypothesis _ | assumption _ | step _ _ | sufficient | assumed | condition _ _
  | branch _ _ | antecedent | had | namedSufficient _ _ =>
    simp [LeafPolicy.retained] at h

theorem mem_useCitations {α : Type} {policy : LeafPolicy} {origin : α → Origin} {only : Bool}
    {used : List α} {citation : Citation}
    (h : citation ∈ policy.useCitations origin only used) :
    only = false ∧ ∃ fact ∈ used, ∃ level label, origin fact = .namedHad level label ∧
      policy.plainWith (origin fact) = true ∧ citation = .namedHad level label := by
  cases only with
  | true => simp [LeafPolicy.useCitations] at h
  | false =>
    simp only [LeafPolicy.useCitations, Bool.false_eq_true, ↓reduceIte, List.mem_filterMap,
      Function.comp_apply] at h
    obtain ⟨fact, member, retained⟩ := h
    exact ⟨rfl, fact, member, retained_eq_some retained⟩

theorem useCitations_eq_nil {α : Type} {policy : LeafPolicy}
    (h : ∀ level label, policy.plainWith (.namedHad level label) = false)
    (origin : α → Origin) (only : Bool) (used : List α) :
    policy.useCitations origin only used = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro citation member
  obtain ⟨_, _, _, level, label, hOrigin, plain, _⟩ := mem_useCitations member
  rw [hOrigin, h] at plain
  exact Bool.false_ne_true plain

theorem names_antecedent {theoremName : String} {origin : Origin} :
    Citation.antecedent.names theoremName origin = true ↔ origin = .antecedent := by
  cases origin <;> simp [Citation.names]

theorem mem_usableFacts_only {α : Type} {origin : α → Origin} {theoremName : String}
    {citations : List Citation} {facts : List α} {fact : α}
    (h : fact ∈ usableFacts origin true theoremName citations facts) :
    fact ∈ facts ∧ (origin fact = .domain ∨
      ∃ citation ∈ citations, citation.names theoremName (origin fact) = true) := by
  obtain ⟨member, keep⟩ := List.mem_filter.mp h
  refine ⟨member, ?_⟩
  rcases usable_only.mp keep with cited | declared
  · exact .inr (List.any_eq_true.mp cited)
  · left
    cases hOrigin : origin fact <;> simp_all [Origin.retention]

theorem mem_usableFacts_plain {α : Type} {origin : α → Origin} {theoremName : String}
    {citations : List Citation} {facts : List α} {fact : α}
    (h : fact ∈ usableFacts origin false theoremName citations facts) :
    fact ∈ facts ∧ (origin fact = .domain ∨ origin fact = .sufficient ∨
      origin fact = .assumed ∨ origin fact = .had ∨
      (∃ level label, origin fact = .namedSufficient level label) ∨
      ∃ citation ∈ citations, citation.names theoremName (origin fact) = true) := by
  obtain ⟨member, keep⟩ := List.mem_filter.mp h
  refine ⟨member, ?_⟩
  by_cases cited : cites theoremName citations (origin fact) = true
  · exact .inr (.inr (.inr (.inr (.inr (List.any_eq_true.mp cited)))))
  · simp only [usable, cited, Bool.false_or] at keep
    cases hOrigin : origin fact <;> simp_all [Origin.retention, Retention.keeps]

theorem reads_namedHad {only : Bool} {scope : List Origin} :
    LeafPolicy.namedHad.reads only scope = true ↔
      only = true ∨ ∃ level label, .namedHad level label ∈ scope := by
  simp only [LeafPolicy.reads, LeafPolicy.namedHad, Bool.or_eq_true, List.any_eq_true]
  constructor
  · rintro (h | ⟨origin, member, plain⟩)
    · exact .inl h
    · cases origin with
      | namedHad level label => exact .inr ⟨level, label, member⟩
      | _ => simp at plain
  · rintro (h | ⟨level, label, member⟩)
    · exact .inl h
    · exact .inr ⟨_, member, rfl⟩

theorem reads_namedSufficient {only : Bool} {scope : List Origin} :
    LeafPolicy.namedSufficient.reads only scope = true ↔
      only = true ∨ ∃ level label, .namedSufficient level label ∈ scope := by
  simp only [LeafPolicy.reads, LeafPolicy.namedSufficient, Bool.or_eq_true, List.any_eq_true]
  constructor
  · rintro (h | ⟨origin, member, plain⟩)
    · exact .inl h
    · cases origin with
      | namedSufficient level label => exact .inr ⟨level, label, member⟩
      | _ => simp at plain
  · rintro (h | ⟨level, label, member⟩)
    · exact .inl h
    · exact .inr ⟨_, member, rfl⟩

theorem reads_or (p q : LeafPolicy) (only : Bool) (scope : List Origin) :
    (p.or q).reads only scope = (p.reads only scope || q.reads only scope) := by
  cases only
  · simp only [LeafPolicy.reads, LeafPolicy.or, Bool.false_or]
    induction scope with
    | nil => rfl
    | cons origin scope ih =>
      simp only [List.any_cons, ih]
      cases p.plainWith origin <;> cases q.plainWith origin <;> simp
  · rfl

theorem retained_or (p q : LeafPolicy) (origin : Origin) :
    (p.or q).retained origin = (p.retained origin).or (q.retained origin) := by
  cases origin with
  | namedHad level label =>
    simp only [LeafPolicy.retained, LeafPolicy.or]
    rcases Bool.eq_false_or_eq_true (p.plainWith (.namedHad level label)) with hp | hp <;>
      rcases Bool.eq_false_or_eq_true (q.plainWith (.namedHad level label)) with hq | hq <;>
      simp [hp, hq]
  | domain | hypothesis _ | assumption _ | step _ _ | sufficient | assumed | condition _ _
  | branch _ _ | antecedent | had | namedSufficient _ _ => rfl

theorem reads_had_or_namedHad {only : Bool} {scope : List Origin} :
    (LeafPolicy.had.or .namedHad).reads only scope = true ↔
      only = true ∨ .had ∈ scope ∨ ∃ level label, .namedHad level label ∈ scope := by
  rw [reads_or, Bool.or_eq_true]
  have had : LeafPolicy.had.reads only scope = true ↔ only = true ∨ .had ∈ scope := by
    simp [LeafPolicy.reads, LeafPolicy.had]
  rw [had, reads_namedHad]
  constructor
  · rintro ((h | h) | (h | h))
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inl h
    · exact .inr (.inr h)
  · rintro (h | h | h)
    · exact .inl (.inl h)
    · exact .inl (.inr h)
    · exact .inr (.inr h)

theorem useCitations_earlier {α : Type} (origin : α → Origin) (only : Bool) (used : List α) :
    [LeafPolicy.byOnly, .sufficient, .sequent, .had].all
      (·.useCitations origin only used = []) := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨useCitations_eq_nil (fun _ _ => rfl) origin only used,
    useCitations_eq_nil (fun _ _ => rfl) origin only used,
    useCitations_eq_nil (fun _ _ => rfl) origin only used,
    useCitations_eq_nil (fun _ _ => rfl) origin only used⟩

theorem mem_usableFacts_using {α : Type} {policy : LeafPolicy} {origin : α → Origin}
    {theoremName : String} {citations : List Citation} {used facts : List α} {fact : α}
    (h : fact ∈ usableFacts origin false theoremName
      (citations ++ policy.useCitations origin false used) facts) :
    fact ∈ facts ∧ (origin fact = .domain ∨ origin fact = .sufficient ∨
      origin fact = .assumed ∨ origin fact = .had ∨
      (∃ level label, origin fact = .namedSufficient level label) ∨
      (∃ citation ∈ citations, citation.names theoremName (origin fact) = true) ∨
      ∃ u ∈ used, origin u = origin fact ∧ (∃ level label, origin fact = .namedHad level label) ∧
        policy.plainWith (origin fact) = true) := by
  obtain ⟨member, kept⟩ := mem_usableFacts_plain h
  refine ⟨member, ?_⟩
  rcases kept with d | s | a | hd | ns | ⟨citation, cited, names⟩
  · exact .inl d
  · exact .inr (.inl s)
  · exact .inr (.inr (.inl a))
  · exact .inr (.inr (.inr (.inl hd)))
  · exact .inr (.inr (.inr (.inr (.inl ns))))
  rcases List.mem_append.mp cited with source | uses
  · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨citation, source, names⟩)))))
  · obtain ⟨_, u, inUsed, level, label, hu, plain, rfl⟩ := mem_useCitations uses
    have hFact := names_namedHad.mp names
    refine .inr (.inr (.inr (.inr (.inr (.inr ⟨u, inUsed, hu.trans hFact.symm,
      ⟨level, label, hFact⟩, hFact ▸ hu ▸ plain⟩)))))

theorem lookupUnique_found {α : Type} {names : α → Bool} {facts : List α} {fact : α}
    (h : lookupUnique names facts = .found fact) : facts.filter names = [fact] := by
  unfold lookupUnique at h
  split at h <;> simp_all

theorem checkCitations_ok {α : Type} {origin : α → Origin} {theoremName : String}
    {citations : List Citation} {facts : List α}
    (h : checkCitations origin theoremName citations facts = .ok ()) :
    ∀ citation ∈ citations,
      ∃ fact, facts.filter (citation.names theoremName ∘ origin) = [fact] := by
  unfold checkCitations at h
  induction citations with
  | nil => simp
  | cons citation rest ih =>
    cases hLookup : lookupUnique (citation.names theoremName ∘ origin) facts with
    | found fact =>
      simp only [List.forM, hLookup, bind, Except.bind] at h
      intro c member
      rcases List.mem_cons.mp member with rfl | member
      · exact ⟨fact, lookupUnique_found hLookup⟩
      · exact ih h c member
    | missing => simp [List.forM, hLookup, bind, Except.bind] at h
    | ambiguous => simp [List.forM, hLookup, bind, Except.bind] at h

theorem mem_select {α κ : Type} [BEq κ] {key : α → κ} {only : Bool} {cited : List α}
    {scope : List (α × Retention)} {fact : α} (h : fact ∈ select key only cited scope) :
    fact ∈ cited ∨ ∃ retention, (fact, retention) ∈ scope ∧ retention.keeps only = true := by
  rcases List.mem_append.mp h with member | member
  · exact .inl member
  · obtain ⟨⟨fact', retention⟩, kept, rfl⟩ := List.mem_map.mp member
    obtain ⟨inScope, keep⟩ := List.mem_filter.mp kept
    exact .inr ⟨retention, inScope, (Bool.and_eq_true _ _ ▸ keep).1⟩

theorem mem_select_only {α κ : Type} [BEq κ] {key : α → κ} {cited : List α}
    {scope : List (α × Retention)} {fact : α} (h : fact ∈ select key true cited scope) :
    fact ∈ cited ∨ (fact, .declaration) ∈ scope := by
  rcases mem_select h with member | ⟨retention, inScope, keep⟩
  · exact .inl member
  · cases retention <;> simp_all [Retention.keeps]

end Silmaril.Proofs.Logic.Temporal.TLA.LeafScope
