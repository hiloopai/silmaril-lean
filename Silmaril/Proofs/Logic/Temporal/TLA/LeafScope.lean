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
  | domain | assumption _ | step _ _ | sufficient | assumed => simp [Citation.names]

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
  | domain | hypothesis _ | assumption _ | sufficient | assumed => simp [Citation.names]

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
      origin fact = .assumed ∨
      ∃ citation ∈ citations, citation.names theoremName (origin fact) = true) := by
  obtain ⟨member, keep⟩ := List.mem_filter.mp h
  refine ⟨member, ?_⟩
  by_cases cited : cites theoremName citations (origin fact) = true
  · exact .inr (.inr (.inr (List.any_eq_true.mp cited)))
  · simp only [usable, cited, Bool.false_or] at keep
    cases hOrigin : origin fact <;> simp_all [Origin.retention, Retention.keeps]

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
