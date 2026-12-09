module

public import Silmaril.Logic.Temporal.TLA.LeafScope.Defs
import Silmaril.Proofs.Logic.Temporal.TLA.LeafScope

/-! # What leaf scoping guarantees

The scoping rules only ever remove facts, never add one, and never accept a name alone as a
fact:

* a declaration domain is always usable (`usable_declaration`), a fact that must be cited is
  usable exactly when cited (`usable_citation`), and under `ONLY` nothing else is
  (`usable_only`);
* `T!lab` names only a hypothesis labelled `lab` of the theorem `T` being proved
  (`names_hypothesis`), an assumption citation names only that named assumption
  (`names_assumption`), and `<level>label` names only that step (`names_step`), or, for a
  named `CASE` step, only its condition inside its proof (`names_condition`) and only its
  judgment after it (`names_branch`). No citation
  names an unnamed `SUFFICES` assertion (`not_names_sufficient`), so `ONLY` always drops it;
  the assertion `F` of a named `<level>label. SUFFICES F` step is named only by that step's
  citation inside its proof (`names_namedSufficient`);
* `usableFacts` is a sublist of the theorem's context (`usableFacts_sublist`), and under
  `ONLY` each kept fact is a domain or is named by a citation (`mem_usableFacts_only`);
* without `ONLY`, each kept fact is a domain, is named by a citation, is a `SUFFICES`
  assertion (of an unnamed step, or of a named step in its own proof), is the assumption of a
  `SUFFICES ASSUME … PROVE` step or is the formula of an unnamed `HAVE` step
  (`mem_usableFacts_plain`): plain `BY` adds no uncited hypothesis,
  assumption or step. No citation names that assumption or that formula either
  (`not_names_assumed`, `not_names_had`), and the generated citation of a `HAVE` step's
  implicit proof names only its generated `Origin.antecedent` fact (`names_antecedent`), which
  source cannot write (`ofName_ne_antecedent`). The formula of a named `HAVE` step, when a
  client tags it `Origin.namedHad`, is named only by its step's citation (`names_namedHad`);
* a policy retains a `USE`d fact only if it is the formula of a named `HAVE` step at which the
  policy reads plain `BY` (`retained_eq_some`), never under `ONLY` (`useCitations_only`), and
  the four earlier policies retain none (`useCitations_eq_nil`). So the selection of a plain
  leaf read with those `USE` citations keeps only a domain, a `SUFFICES` assertion or
  assumption, the formula of an unnamed `HAVE`, a fact the source cites, or a named `HAVE`
  formula reported `USE`d and named by the policy (`mem_usableFacts_using`);
* `LeafPolicy.byOnly` reads exactly the `BY ONLY` leaves (`reads_byOnly`),
  `LeafPolicy.sufficient` reads plain `BY` only in a scope with a `SUFFICES` assertion
  (`reads_sufficient`), `LeafPolicy.sequent` only in a scope with a `SUFFICES` assertion
  or a `SUFFICES ASSUME … PROVE` assumption (`reads_sequent`), and `LeafPolicy.had` only in a
  scope with the formula of an unnamed `HAVE` step (`reads_had`), `LeafPolicy.namedHad`
  only in a scope with the formula of a named `HAVE` step (`reads_namedHad`), and
  `LeafPolicy.namedSufficient` only in the proof of a named `SUFFICES F` step
  (`reads_namedSufficient`);
* `LeafPolicy.or p q` reads exactly the leaves `p` or `q` reads (`reads_or`) and retains
  exactly the `USE`d facts `p` or `q` retains (`retained_or`): composing policies widens
  neither, and `LeafPolicy.had.or .namedHad` reads plain `BY` only in a scope with the formula
  of an unnamed or a named `HAVE` step (`reads_had_or_namedHad`);
* when `checkCitations` succeeds, every citation names exactly one fact
  (`checkCitations_ok`), so no citation is dropped or resolved by choice;
* `select` draws only from the citations and the given scope (`mem_select`), and under
  `ONLY` the uncited facts it keeps are declaration domains (`mem_select_only`).
-/

@[expose] public section

namespace Silmaril.Logic.Temporal.TLA.LeafScope

open Surface (Ident)

theorem usable_declaration (only cited : Bool) : usable only cited .declaration = true := by
  cases cited <;> rfl

theorem usable_citation (only cited : Bool) : usable only cited .citation = cited := by
  cases cited <;> rfl

theorem usable_only {cited : Bool} {retention : Retention} :
    usable true cited retention = true ↔ cited = true ∨ retention = .declaration :=
  Proofs.Logic.Temporal.TLA.LeafScope.usable_only

theorem names_hypothesis {theoremName owner label : Ident} {origin : Origin} :
    (Citation.hypothesis owner label).names theoremName origin = true ↔
      owner = theoremName ∧ origin = .hypothesis (some label) :=
  Proofs.Logic.Temporal.TLA.LeafScope.names_hypothesis

theorem names_assumption {theoremName name : Ident} {origin : Origin} :
    (Citation.assumption name).names theoremName origin = true ↔
      origin = .assumption (some name) :=
  Proofs.Logic.Temporal.TLA.LeafScope.names_assumption

theorem names_step {theoremName : Ident} {level : Nat} {label : Ident} {origin : Origin} :
    (Citation.step level label).names theoremName origin = true ↔ origin = .step level label :=
  Proofs.Logic.Temporal.TLA.LeafScope.names_step

/-- In the proof of the named `CASE` step `<level>label`, its name cites only its condition. -/
theorem names_condition {theoremName : Ident} {level : Nat} {label : Ident} {origin : Origin} :
    (Citation.condition level label).names theoremName origin = true ↔
      origin = .condition level label :=
  Proofs.Logic.Temporal.TLA.LeafScope.names_condition

/-- After the named `CASE` step `<level>label`, its name cites only its judgment. -/
theorem names_branch {theoremName : Ident} {level : Nat} {label : Ident} {origin : Origin} :
    (Citation.branch level label).names theoremName origin = true ↔
      origin = .branch level label :=
  Proofs.Logic.Temporal.TLA.LeafScope.names_branch

theorem not_names_sufficient {theoremName : Ident} (citation : Citation) :
    citation.names theoremName .sufficient = false := by
  cases citation <;> rfl

theorem not_names_assumed {theoremName : Ident} (citation : Citation) :
    citation.names theoremName .assumed = false := by
  cases citation <;> rfl

/-- After a named `HAVE` step `<level>label`, its name cites only its formula. -/
theorem names_namedHad {theoremName : Ident} {level : Nat} {label : Ident} {origin : Origin} :
    (Citation.namedHad level label).names theoremName origin = true ↔
      origin = .namedHad level label :=
  Proofs.Logic.Temporal.TLA.LeafScope.names_namedHad

/-- In the proof of the named `SUFFICES F` step `<level>label`, its name cites only `F`. -/
theorem names_namedSufficient {theoremName : Ident} {level : Nat} {label : Ident}
    {origin : Origin} :
    (Citation.namedSufficient level label).names theoremName origin = true ↔
      origin = .namedSufficient level label :=
  Proofs.Logic.Temporal.TLA.LeafScope.names_namedSufficient

/-- The generated citation of a `HAVE` step's implicit proof names only its generated fact. -/
theorem names_antecedent {theoremName : Ident} {origin : Origin} :
    Citation.antecedent.names theoremName origin = true ↔ origin = .antecedent :=
  Proofs.Logic.Temporal.TLA.LeafScope.names_antecedent

/-- Source cannot write the generated citation: no citation name reads as it. -/
theorem ofName_ne_antecedent {theorems : List Ident} (name : Name) :
    Citation.ofName theorems name ≠ .ok .antecedent := by
  cases name with
  | ident name =>
    simp only [Citation.ofName]
    split <;> simp
  | qualified owner first rest => cases rest <;> simp [Citation.ofName]
  | step => simp [Citation.ofName]

/-- No citation names the formula of an unnamed `HAVE` step, so `ONLY` always drops it. -/
theorem not_names_had {theoremName : Ident} (citation : Citation) :
    citation.names theoremName .had = false := by
  cases citation <;> rfl

theorem usableFacts_sublist {α : Type} (origin : α → Origin) (only : Bool) (theoremName : Ident)
    (citations : List Citation) (facts : List α) :
    (usableFacts origin only theoremName citations facts).Sublist facts :=
  List.filter_sublist

theorem mem_usableFacts_only {α : Type} {origin : α → Origin} {theoremName : Ident}
    {citations : List Citation} {facts : List α} {fact : α}
    (h : fact ∈ usableFacts origin true theoremName citations facts) :
    fact ∈ facts ∧ (origin fact = .domain ∨
      ∃ citation ∈ citations, citation.names theoremName (origin fact) = true) :=
  Proofs.Logic.Temporal.TLA.LeafScope.mem_usableFacts_only h

theorem mem_usableFacts_plain {α : Type} {origin : α → Origin} {theoremName : Ident}
    {citations : List Citation} {facts : List α} {fact : α}
    (h : fact ∈ usableFacts origin false theoremName citations facts) :
    fact ∈ facts ∧ (origin fact = .domain ∨ origin fact = .sufficient ∨
      origin fact = .assumed ∨ origin fact = .had ∨
      (∃ level label, origin fact = .namedSufficient level label) ∨
      ∃ citation ∈ citations, citation.names theoremName (origin fact) = true) :=
  Proofs.Logic.Temporal.TLA.LeafScope.mem_usableFacts_plain h

theorem reads_byOnly (only : Bool) (scope : List Origin) :
    LeafPolicy.byOnly.reads only scope = only := by
  cases only <;> simp [LeafPolicy.reads, LeafPolicy.byOnly]

theorem reads_sufficient {only : Bool} {scope : List Origin} :
    LeafPolicy.sufficient.reads only scope = true ↔ only = true ∨ .sufficient ∈ scope := by
  simp [LeafPolicy.reads, LeafPolicy.sufficient]

theorem reads_sequent {only : Bool} {scope : List Origin} :
    LeafPolicy.sequent.reads only scope = true ↔
      only = true ∨ .sufficient ∈ scope ∨ .assumed ∈ scope := by
  simp only [LeafPolicy.reads, LeafPolicy.sequent, Bool.or_eq_true, List.any_eq_true,
    beq_iff_eq]
  constructor
  · rintro (h | ⟨o, m, rfl | rfl⟩)
    · exact .inl h
    · exact .inr (.inl m)
    · exact .inr (.inr m)
  · rintro (h | m | m)
    · exact .inl h
    · exact .inr ⟨_, m, .inl rfl⟩
    · exact .inr ⟨_, m, .inr rfl⟩

theorem reads_had {only : Bool} {scope : List Origin} :
    LeafPolicy.had.reads only scope = true ↔ only = true ∨ .had ∈ scope := by
  simp [LeafPolicy.reads, LeafPolicy.had]

theorem reads_namedHad {only : Bool} {scope : List Origin} :
    LeafPolicy.namedHad.reads only scope = true ↔
      only = true ∨ ∃ level label, .namedHad level label ∈ scope :=
  Proofs.Logic.Temporal.TLA.LeafScope.reads_namedHad

/-- `LeafPolicy.namedSufficient` reads plain `BY` only in the proof of a named `SUFFICES F`
step: in a scope with its formula. -/
theorem reads_namedSufficient {only : Bool} {scope : List Origin} :
    LeafPolicy.namedSufficient.reads only scope = true ↔
      only = true ∨ ∃ level label, .namedSufficient level label ∈ scope :=
  Proofs.Logic.Temporal.TLA.LeafScope.reads_namedSufficient

/-- Composing two policies reads exactly the leaves one of them reads: `LeafPolicy.or` adds
no leaf that neither policy reads, and changes neither policy. -/
theorem reads_or (p q : LeafPolicy) (only : Bool) (scope : List Origin) :
    (p.or q).reads only scope = (p.reads only scope || q.reads only scope) :=
  Proofs.Logic.Temporal.TLA.LeafScope.reads_or p q only scope

/-- `LeafPolicy.had.or .namedHad` reads plain `BY` exactly in a scope with the formula of an
unnamed or of a named `HAVE` step. -/
theorem reads_had_or_namedHad {only : Bool} {scope : List Origin} :
    (LeafPolicy.had.or .namedHad).reads only scope = true ↔
      only = true ∨ .had ∈ scope ∨ ∃ level label, .namedHad level label ∈ scope :=
  Proofs.Logic.Temporal.TLA.LeafScope.reads_had_or_namedHad

/-! ### `USE`d facts at a plain leaf -/

/-- A policy retains a `USE`d fact only as the citation of the formula of a named `HAVE` step,
and only where it reads plain `BY` at that formula. -/
theorem retained_eq_some {policy : LeafPolicy} {origin : Origin} {citation : Citation}
    (h : policy.retained origin = some citation) :
    ∃ level label, origin = .namedHad level label ∧ policy.plainWith origin = true ∧
      citation = .namedHad level label :=
  Proofs.Logic.Temporal.TLA.LeafScope.retained_eq_some h

/-- Composing two policies retains exactly the `USE`d facts one of them retains. -/
theorem retained_or (p q : LeafPolicy) (origin : Origin) :
    (p.or q).retained origin = (p.retained origin).or (q.retained origin) :=
  Proofs.Logic.Temporal.TLA.LeafScope.retained_or p q origin

/-- `ONLY` ignores every uncited `USE`d fact. -/
theorem useCitations_only {α : Type} (policy : LeafPolicy) (origin : α → Origin)
    (used : List α) : policy.useCitations origin true used = [] := rfl

/-- Each `USE` citation stands for a reported fact whose origin is the formula of a named
`HAVE` step that the policy names, at a plain leaf. -/
theorem mem_useCitations {α : Type} {policy : LeafPolicy} {origin : α → Origin} {only : Bool}
    {used : List α} {citation : Citation}
    (h : citation ∈ policy.useCitations origin only used) :
    only = false ∧ ∃ fact ∈ used, ∃ level label, origin fact = .namedHad level label ∧
      policy.plainWith (origin fact) = true ∧ citation = .namedHad level label :=
  Proofs.Logic.Temporal.TLA.LeafScope.mem_useCitations h

/-- A policy that does not read plain `BY` at named `HAVE` formulas retains no `USE`d fact. -/
theorem useCitations_eq_nil {α : Type} {policy : LeafPolicy}
    (h : ∀ level label, policy.plainWith (.namedHad level label) = false)
    (origin : α → Origin) (only : Bool) (used : List α) :
    policy.useCitations origin only used = [] :=
  Proofs.Logic.Temporal.TLA.LeafScope.useCitations_eq_nil h origin only used

/-- `byOnly`, `sufficient`, `sequent` and `had` retain no `USE`d fact, so reading a leaf under
them is unchanged. -/
theorem useCitations_earlier {α : Type} (origin : α → Origin) (only : Bool) (used : List α) :
    [LeafPolicy.byOnly, .sufficient, .sequent, .had].all
      (·.useCitations origin only used = []) :=
  Proofs.Logic.Temporal.TLA.LeafScope.useCitations_earlier origin only used

/-- The selection of a plain leaf read with its `USE` citations: each kept fact is a domain, a
fact the context makes usable (a `SUFFICES` assertion, named or not, or assumption, an unnamed
`HAVE` formula), a fact a source citation names, or the formula of a named `HAVE` step that the
policy reads plain `BY` at and that a reported `USE`d fact has as origin. No hypothesis,
assumption or other step is ever kept without a source citation. -/
theorem mem_usableFacts_using {α : Type} {policy : LeafPolicy} {origin : α → Origin}
    {theoremName : Ident} {citations : List Citation} {used facts : List α} {fact : α}
    (h : fact ∈ usableFacts origin false theoremName
      (citations ++ policy.useCitations origin false used) facts) :
    fact ∈ facts ∧ (origin fact = .domain ∨ origin fact = .sufficient ∨
      origin fact = .assumed ∨ origin fact = .had ∨
      (∃ level label, origin fact = .namedSufficient level label) ∨
      (∃ citation ∈ citations, citation.names theoremName (origin fact) = true) ∨
      ∃ u ∈ used, origin u = origin fact ∧ (∃ level label, origin fact = .namedHad level label) ∧
        policy.plainWith (origin fact) = true) :=
  Proofs.Logic.Temporal.TLA.LeafScope.mem_usableFacts_using h

theorem lookupUnique_found {α : Type} {names : α → Bool} {facts : List α} {fact : α}
    (h : lookupUnique names facts = .found fact) : facts.filter names = [fact] :=
  Proofs.Logic.Temporal.TLA.LeafScope.lookupUnique_found h

theorem checkCitations_ok {α : Type} {origin : α → Origin} {theoremName : Ident}
    {citations : List Citation} {facts : List α}
    (h : checkCitations origin theoremName citations facts = .ok ()) :
    ∀ citation ∈ citations,
      ∃ fact, facts.filter (citation.names theoremName ∘ origin) = [fact] :=
  Proofs.Logic.Temporal.TLA.LeafScope.checkCitations_ok h

theorem mem_select {α κ : Type} [BEq κ] {key : α → κ} {only : Bool} {cited : List α}
    {scope : List (α × Retention)} {fact : α} (h : fact ∈ select key only cited scope) :
    fact ∈ cited ∨ ∃ retention, (fact, retention) ∈ scope ∧ retention.keeps only = true :=
  Proofs.Logic.Temporal.TLA.LeafScope.mem_select h

theorem mem_select_only {α κ : Type} [BEq κ] {key : α → κ} {cited : List α}
    {scope : List (α × Retention)} {fact : α} (h : fact ∈ select key true cited scope) :
    fact ∈ cited ∨ (fact, .declaration) ∈ scope :=
  Proofs.Logic.Temporal.TLA.LeafScope.mem_select_only h

end Silmaril.Logic.Temporal.TLA.LeafScope
