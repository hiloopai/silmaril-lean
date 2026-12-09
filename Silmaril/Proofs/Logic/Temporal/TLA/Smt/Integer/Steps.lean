module

public import Silmaril.Logic.Temporal.TLA.Smt.Integer.Steps.Defs
public import Silmaril.Logic.Temporal.TLA.Smt.Integer.Leaf.Thms

public section

namespace Silmaril.Proofs.Logic.Temporal.TLA.Smt.Integer.Steps

open Silmaril.Logic.Temporal.TLA Smt.Integer Smt.Integer.Steps Smt.Integer.Leaf
open DataElab.Tagged

universe u

theorem valid_of_suffices {policy : Policy.{u}} {s : Statement} {formula : Term}
    (justification : (assuming s formula).obligation.Valid policy)
    (continuation : (asserting s formula).obligation.Valid policy) :
    s.obligation.Valid policy := by
  intro v context
  apply justification v
  intro h member
  simp only [assuming, Statement.obligation, List.map_append, List.map_cons,
    List.map_nil, List.mem_append, List.mem_singleton] at member
  rcases member with member | rfl
  · exact context h member
  · exact continuation v context

/-- The justification of a named `SUFFICES F` has the obligation of the unnamed one's: the facts
differ only in the origin of `F`. -/
theorem namedAssuming_obligation {s : Statement} {level : Nat} {label : String}
    {formula : Term} :
    (namedAssuming s level label formula).obligation = (assuming s formula).obligation := by
  simp [namedAssuming, assuming, Statement.obligation]

/-- The named `SUFFICES F` cut, by the unnamed one. -/
theorem valid_of_namedSuffices {policy : Policy.{u}} {s : Statement} {level : Nat}
    {label : String} {formula : Term}
    (justification : (namedAssuming s level label formula).obligation.Valid policy)
    (continuation : (asserting s formula).obligation.Valid policy) :
    s.obligation.Valid policy :=
  valid_of_suffices (namedAssuming_obligation ▸ justification) continuation

theorem valid_of_step {policy : Policy.{u}} {s : Statement} {level : Nat} {label : String}
    {formula : Term} (established : (asserting s formula).obligation.Valid policy)
    (closed : (after s level label formula).obligation.Valid policy) :
    s.obligation.Valid policy := by
  intro v context
  apply closed v
  intro h member
  simp only [after, Statement.obligation, List.map_append, List.map_cons,
    List.map_nil, List.mem_append, List.mem_singleton] at member
  rcases member with member | rfl
  · exact context h member
  · exact established v context

/-- Where `H` is decided, `H => F` holds as soon as `F` follows from `H`. -/
theorem holds_conditional {policy : Policy.{u}} {v : DataElab.Valuation Data.Tagged.Value.{u}}
    {s : Statement} {premise conclusion : Term} (decided : decides s premise = true)
    (context : ∀ h ∈ s.obligation.hypotheses, Holds policy v h)
    (opened : Holds policy v premise → Holds policy v conclusion) :
    Holds policy v (conditional premise conclusion) := by
  obtain ⟨φ, hφ⟩ := Option.isSome_iff_exists.mp decided
  have typed := typed_of_holds context
  have hb := eval_bool (policy := policy) typed hφ
  unfold Holds at opened ⊢
  change DataElab.Logic.eval .implies policy.booleans (eval policy v premise)
    (eval policy v conclusion) = _
  rw [hb]
  cases hφv : (model _ v).eval φ with
  | false =>
    simp [DataElab.Logic.eval, Policy.booleans]
  | true =>
    have := opened (by rw [hb, hφv]; rfl)
    simp [DataElab.Logic.eval, this]

/-- Where every `Hᵢ` is decided, `H₁ => … => Hₖ => F` holds as soon as `F` follows from all of
them. -/
theorem holds_conditionals {policy : Policy.{u}} {v : DataElab.Valuation Data.Tagged.Value.{u}}
    {s : Statement} {conclusion : Term}
    (context : ∀ h ∈ s.obligation.hypotheses, Holds policy v h) :
    ∀ {premises : List Term}, premises.all (decides s) = true →
      ((∀ p ∈ premises, Holds policy v p) → Holds policy v conclusion) →
      Holds policy v (conditionals premises conclusion)
  | [], _, opened => opened fun _ member => nomatch member
  | premise :: rest, decided, opened => by
    simp only [List.all_cons, Bool.and_eq_true] at decided
    refine holds_conditional decided.1 context fun first =>
      holds_conditionals context decided.2 fun others => opened fun p member => ?_
    rcases List.mem_cons.mp member with rfl | member
    · exact first
    · exact others p member

/-- `TRUE /\ TRUE` is `TRUE`, under every Boolean policy. -/
theorem and_trueValue {V : Type u} (B : DataElab.Booleans V) :
    DataElab.Logic.eval .and B B.trueValue B.trueValue = B.trueValue := by
  have distinct : B.trueValue ≠ B.falseValue := fun same =>
    B.not_holds_false (same ▸ B.holds_true)
  simp [DataElab.Logic.eval, distinct, DataElab.Booleans.IsBoolean, DataElab.Logic.holds,
    DataElab.Booleans.ofProp, B.holds_true]

/-- `first /\ H₂ /\ … /\ Hₖ` holds wherever `first` and each `Hᵢ` do. -/
theorem holds_conjoin {policy : Policy.{u}} {v : DataElab.Valuation Data.Tagged.Value.{u}} :
    ∀ {first : Term} {rest : List Term}, Holds policy v first →
      (∀ p ∈ rest, Holds policy v p) → Holds policy v (conjunction.conjoin first rest)
  | _, [], first, _ => first
  | head, next :: rest, first, others => by
    have tail := holds_conjoin (first := next) (rest := rest) (others next List.mem_cons_self)
      fun p member => others p (List.mem_cons_of_mem _ member)
    unfold Holds at first tail ⊢
    change DataElab.Logic.eval .and policy.booleans (eval policy v head)
      (eval policy v (conjunction.conjoin next rest)) = _
    rw [first, tail, and_trueValue]

/-- The conjunction of the assumptions holds wherever each of them does. No assumption need be
decided. -/
theorem holds_conjunction {policy : Policy.{u}} {v : DataElab.Valuation Data.Tagged.Value.{u}} :
    ∀ {premises : List Term}, (∀ p ∈ premises, Holds policy v p) →
      Holds policy v (conjunction premises)
  | [], _ => rfl
  | premise :: _, all => holds_conjoin (all premise List.mem_cons_self)
      fun p member => all p (List.mem_cons_of_mem _ member)

/-- The `SUFFICES ASSUME H₁, …, Hₖ PROVE F` cut, for any further facts `opened` of the rest of
the block that hold wherever all the assumptions do: the goal under the context and the
conditional, and `F` under the context and `opened`, give the goal under the context. -/
theorem valid_of_sequentCut {policy : Policy.{u}} {origin : LeafScope.Origin} {s : Statement}
    {premises : List Term} {conclusion : Term} {opened : List Fact}
    (opens : ∀ v, (∀ p ∈ premises, Holds policy v p) → ∀ f ∈ opened, Holds policy v f.term)
    (justification : (assumingSequents origin s premises conclusion).obligation.Valid policy)
    (continuation : (openingWith s opened conclusion).obligation.Valid policy) :
    s.obligation.Valid policy := by
  intro v context
  apply justification v
  intro h member
  by_cases decided : premises.all (decides s) = true
  · simp only [assumingSequents, decided, ite_true, Statement.obligation, List.map_append,
      List.map_cons, List.map_nil, List.mem_append, List.mem_singleton] at member
    rcases member with member | rfl
    · exact context h member
    · refine holds_conditionals context decided fun all => continuation v ?_
      intro h' member'
      simp only [openingWith, Statement.obligation, List.map_append, List.mem_append] at member'
      rcases member' with member' | member'
      · exact context h' member'
      · obtain ⟨f, mem, rfl⟩ := List.mem_map.mp member'
        exact opens v all f mem
  · simp only [assumingSequents, decided, Bool.false_eq_true, ite_false] at member
    exact context h member

/-- Each assumption, as its own fact, holds wherever all of them do. -/
theorem components_opens {policy : Policy.{u}} {origin : LeafScope.Origin}
    {premises : List Term} (v : DataElab.Valuation Data.Tagged.Value.{u})
    (all : ∀ p ∈ premises, Holds policy v p) :
    ∀ f ∈ components origin premises, Holds policy v f.term := by
  intro f member
  obtain ⟨p, mem, rfl⟩ := List.mem_map.mp member
  exact all p mem

/-- The conjunction of the assumptions, as one fact, holds wherever all of them do. -/
theorem combined_opens {policy : Policy.{u}} {origin : LeafScope.Origin}
    {premises : List Term} (v : DataElab.Valuation Data.Tagged.Value.{u})
    (all : ∀ p ∈ premises, Holds policy v p) :
    ∀ f ∈ combined origin premises, Holds policy v f.term := by
  intro f member
  rw [combined, List.mem_singleton] at member
  subst member
  exact holds_conjunction all

/-- The list cut with each assumption its own fact in the rest of the block. -/
theorem valid_of_componentsCut {policy : Policy.{u}} {origin tag : LeafScope.Origin}
    {s : Statement} {premises : List Term} {conclusion : Term}
    (justification : (assumingSequents origin s premises conclusion).obligation.Valid policy)
    (continuation :
      (openingWith s (components tag premises) conclusion).obligation.Valid policy) :
    s.obligation.Valid policy :=
  valid_of_sequentCut components_opens justification continuation

/-- The list cut with the conjunction of the assumptions as one fact in the rest of the
block. -/
theorem valid_of_combinedCut {policy : Policy.{u}} {origin tag : LeafScope.Origin}
    {s : Statement} {premises : List Term} {conclusion : Term}
    (justification : (assumingSequents origin s premises conclusion).obligation.Valid policy)
    (continuation :
      (openingWith s (combined tag premises) conclusion).obligation.Valid policy) :
    s.obligation.Valid policy :=
  valid_of_sequentCut combined_opens justification continuation

/-- The obligation of a `SUFFICES ASSUME` step's proof does not depend on the conditional's
origin. -/
theorem assumingSequents_obligation {origin other : LeafScope.Origin} {s : Statement}
    {premises : List Term} {conclusion : Term} :
    (assumingSequents origin s premises conclusion).obligation =
      (assumingSequents other s premises conclusion).obligation := by
  unfold assumingSequents
  by_cases decided : premises.all (decides s) = true <;> simp [decided, Statement.obligation]

/-- The proof of the one-assumption step is the list form at `[H]`. -/
theorem assumingSequent_eq_assumingSequents {s : Statement} {premise conclusion : Term} :
    assumingSequent s premise conclusion = assumingSequents .sufficient s [premise] conclusion := by
  simp [assumingSequent, assumingSequents, conditionals]

/-- The rest of the block after the one-assumption step is the list form at `[H]`, with `H` its
own fact. -/
theorem opening_eq_openingWith {s : Statement} {premise conclusion : Term} :
    opening s premise conclusion = openingWith s (components .assumed [premise]) conclusion :=
  rfl

/-- The `SUFFICES ASSUME H PROVE F` cut: the list cut at `[H]`. -/
theorem valid_of_sufficesSequent {policy : Policy.{u}} {s : Statement} {premise conclusion : Term}
    (justification : (assumingSequent s premise conclusion).obligation.Valid policy)
    (continuation : (opening s premise conclusion).obligation.Valid policy) :
    s.obligation.Valid policy :=
  valid_of_componentsCut (assumingSequent_eq_assumingSequents ▸ justification)
    (opening_eq_openingWith ▸ continuation)

/-- The justification of a named `SUFFICES ASSUME H PROVE F` with one assumption has the
obligation of the unnamed one's: the facts differ only in the origin of the conditional. -/
theorem namedAssumingSequent_obligation {s : Statement} {level : Nat} {label : String}
    {premise conclusion : Term} :
    (namedAssumingSequent s level label [premise] conclusion).obligation =
      (assumingSequent s premise conclusion).obligation := by
  rw [assumingSequent_eq_assumingSequents]
  exact assumingSequents_obligation

/-- The rest of the block after a named `SUFFICES ASSUME H PROVE F` with one assumption has the
obligation of the unnamed one's: the conjunction of `[H]` is `H`, and only its origin
differs. -/
theorem namedOpening_obligation {s : Statement} {level : Nat} {label : String}
    {premise conclusion : Term} :
    (namedOpening s level label [premise] conclusion).obligation =
      (opening s premise conclusion).obligation := by
  simp [namedOpening, openingWith, combined, conjunction, conjunction.conjoin, opening,
    Statement.obligation]

/-- The named `SUFFICES ASSUME H₁, …, Hₖ PROVE F` cut: the list cut with the conjunction of the
assumptions behind the step's name. -/
theorem valid_of_namedSufficesSequent {policy : Policy.{u}} {s : Statement} {level : Nat}
    {label : String} {premises : List Term} {conclusion : Term}
    (justification : (namedAssumingSequent s level label premises conclusion).obligation.Valid
      policy)
    (continuation : (namedOpening s level label premises conclusion).obligation.Valid policy) :
    s.obligation.Valid policy :=
  valid_of_combinedCut justification continuation

/-- The named `CASE P` cut: the branch `P => G` holds wherever the context does, because `G`
follows from the context and `P`, and `P` is decided. -/
theorem valid_of_caseOf {policy : Policy.{u}} {s : Statement} {level : Nat} {label : String}
    {condition : Term}
    (proof : (supposing s level label condition).obligation.Valid policy)
    (rest : (branching s level label condition).obligation.Valid policy) :
    s.obligation.Valid policy := by
  intro v context
  apply rest v
  intro h member
  by_cases decided : decides s condition = true
  · simp only [branching, decided, ite_true, Statement.obligation, List.map_append,
      List.map_cons, List.map_nil, List.mem_append, List.mem_singleton] at member
    rcases member with member | rfl
    · exact context h member
    · refine holds_conditional decided context fun supposed => proof v ?_
      intro h' member'
      simp only [supposing, Statement.obligation, List.map_append, List.map_cons,
        List.map_nil, List.mem_append, List.mem_singleton] at member'
      rcases member' with member' | rfl
      · exact context h' member'
      · exact supposed
  · simp only [branching, decided, Bool.false_eq_true, ite_false] at member
    exact context h member

/-- The sides of a `HAVE` step's goal: the goal is `H => G`, and `H` is decided. -/
theorem implication_some {s : Statement} {premise conclusion : Term}
    (h : implication s = some (premise, conclusion)) :
    s.goal = conditional premise conclusion ∧ decides s premise = true := by
  unfold implication at h
  split at h
  · rename_i left right goal
    by_cases decided : decides s left = true
    · simp only [decided, ite_true, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨goal, decided⟩
    · simp [decided] at h
  · cases h

/-- The `HAVE F` cut: `F` under the context and `H`, and `G` under the context and `F`, give
`H => G` under the context, where `H` is decided. -/
theorem valid_of_have {policy : Policy.{u}} {s : Statement} {fact : Term}
    (justification : (justifying s fact).obligation.Valid policy)
    (continuation : (having s fact).obligation.Valid policy) :
    s.obligation.Valid policy := by
  cases parts : implication s with
  | none =>
    simp only [justifying, parts] at justification
    exact justification
  | some sides =>
    obtain ⟨premise, conclusion⟩ := sides
    obtain ⟨goal, decided⟩ := implication_some parts
    simp only [justifying, parts] at justification
    simp only [having, parts] at continuation
    intro v context
    change Holds policy v s.goal
    rw [goal]
    refine holds_conditional decided context fun antecedent => continuation v ?_
    intro h member
    simp only [Statement.obligation, List.map_append, List.map_cons, List.map_nil,
      List.mem_append, List.mem_singleton] at member
    rcases member with member | rfl
    · exact context h member
    · apply justification v
      intro h' member'
      simp only [Statement.obligation, List.map_append, List.map_cons, List.map_nil,
        List.mem_append, List.mem_singleton] at member'
      rcases member' with member' | rfl
      · exact context h' member'
      · exact antecedent

/-- The implicit proof of `HAVE F`, read exactly, has the obligation of the proof of
`SUFFICES ASSUME F PROVE G`, whatever the sequent's origin. -/
theorem haveSequent_obligation {s : Statement} {origin : LeafScope.Origin}
    {fact conclusion : Term} (h : consequent s = some conclusion) :
    (haveSequent origin s fact).obligation = (assumingSequent s fact conclusion).obligation := by
  unfold haveSequent assumingSequent
  rw [h]
  by_cases decided : decides s fact = true <;>
    simp [decided, Statement.obligation]

/-- The rest of the block after `HAVE F`, read exactly, has the obligation of the rest of the
block after `SUFFICES ASSUME F PROVE G`, whatever the origin of `F`. -/
theorem haveContinuation_obligation {s : Statement} {origin : LeafScope.Origin}
    {fact conclusion : Term} (h : consequent s = some conclusion) :
    (haveContinuation origin s fact).obligation = (opening s fact conclusion).obligation := by
  unfold haveContinuation opening
  rw [h]
  simp [Statement.obligation]

/-- The exact `HAVE F` cut, for any origins of the sequent and of `F`, by the
`SUFFICES ASSUME F PROVE G` cut. -/
theorem valid_of_haveCut {policy : Policy.{u}} {s : Statement}
    {sequent continued : LeafScope.Origin} {fact : Term}
    (justification : (haveSequent sequent s fact).obligation.Valid policy)
    (continuation : (haveContinuation continued s fact).obligation.Valid policy) :
    s.obligation.Valid policy := by
  cases h : consequent s with
  | none =>
    simp only [haveSequent, h] at justification
    exact justification
  | some conclusion =>
    exact valid_of_sufficesSequent (premise := fact) (conclusion := conclusion)
      (haveSequent_obligation h ▸ justification) (haveContinuation_obligation h ▸ continuation)

/-- The implicit proof of a named `HAVE F` has the obligation of the proof of
`SUFFICES ASSUME F PROVE G`: the facts differ only in their origins. -/
theorem sequencing_obligation {s : Statement} {level : Nat} {label : String}
    {fact conclusion : Term}
    (h : consequent s = some conclusion) :
    (sequencing s level label fact).obligation =
      (assumingSequent s fact conclusion).obligation :=
  haveSequent_obligation h

/-- The rest of the block after a named `HAVE F` has the obligation of the rest of the block
after `SUFFICES ASSUME F PROVE G`. -/
theorem naming_obligation {s : Statement} {level : Nat} {label : String}
    {fact conclusion : Term}
    (h : consequent s = some conclusion) :
    (naming s level label fact).obligation = (opening s fact conclusion).obligation :=
  haveContinuation_obligation h

/-- The named `HAVE F` cut, by the `SUFFICES ASSUME F PROVE G` cut. -/
theorem valid_of_namedHave {policy : Policy.{u}} {s : Statement} {level : Nat}
    {label : String} {fact : Term}
    (justification : (sequencing s level label fact).obligation.Valid policy)
    (continuation : (naming s level label fact).obligation.Valid policy) :
    s.obligation.Valid policy :=
  valid_of_haveCut justification continuation

/-- The rest of the block after a named `HAVE F` tagged for a plain-`BY` policy has the
obligation of the rest of the block of the default reading. -/
theorem namedHaving_obligation {s : Statement} {level : Nat} {label : String} {fact : Term} :
    (namedHaving s level label fact).obligation = (naming s level label fact).obligation := by
  unfold namedHaving naming haveContinuation
  split <;> simp [Statement.obligation]

/-- The named `HAVE F` cut with `F` tagged for a plain-`BY` policy, by the
`SUFFICES ASSUME F PROVE G` cut. -/
theorem valid_of_namedHad {policy : Policy.{u}} {s : Statement} {level : Nat}
    {label : String} {fact : Term}
    (justification : (sequencing s level label fact).obligation.Valid policy)
    (continuation : (namedHaving s level label fact).obligation.Valid policy) :
    s.obligation.Valid policy :=
  valid_of_haveCut justification continuation

/-- The exact unnamed `HAVE F` cut, by the `SUFFICES ASSUME F PROVE G` cut. -/
theorem valid_of_exactHave {policy : Policy.{u}} {s : Statement} {fact : Term}
    (justification : (exactJustifying s fact).obligation.Valid policy)
    (continuation : (exactHaving s fact).obligation.Valid policy) :
    s.obligation.Valid policy :=
  valid_of_haveCut justification continuation

/-- Where `P` and `Q` are decided, `P \/ Q` holds only where one of them does. -/
theorem holds_or {policy : Policy.{u}} {v : DataElab.Valuation Data.Tagged.Value.{u}}
    {s : Statement} {first second : Term} (decidedFirst : decides s first = true)
    (decidedSecond : decides s second = true)
    (context : ∀ h ∈ s.obligation.hypotheses, Holds policy v h)
    (holds : Holds policy v (.logic .or first second)) :
    Holds policy v first ∨ Holds policy v second := by
  obtain ⟨φ, hφ⟩ := Option.isSome_iff_exists.mp decidedFirst
  obtain ⟨ψ, hψ⟩ := Option.isSome_iff_exists.mp decidedSecond
  have typed := typed_of_holds context
  have hb := eval_bool (policy := policy) typed hφ
  have hc := eval_bool (policy := policy) typed hψ
  unfold Holds at holds ⊢
  change DataElab.Logic.eval .or policy.booleans (eval policy v first)
    (eval policy v second) = _ at holds
  rw [hb, hc] at holds ⊢
  cases hφv : (model _ v).eval φ <;> cases hψv : (model _ v).eval ψ <;>
    simp only [hφv, hψv] at holds ⊢ <;>
    simp_all [DataElab.Logic.eval, Policy.booleans, DataElab.Logic.holds,
      DataElab.Booleans.IsBoolean, DataElab.Booleans.ofProp,
      Data.Tagged.Value.boolean_injective.eq_iff]

/-- Disjunction elimination: `G` under the context and `P`, `G` under the context and `Q`,
and `P \/ Q` under the context give `G` under the context, where `P` and `Q` are decided. -/
theorem valid_of_cases {policy : Policy.{u}} {s : Statement} {first second : Term}
    {firstLevel secondLevel : Nat} {firstLabel secondLabel : String}
    (decidedFirst : decides s first = true) (decidedSecond : decides s second = true)
    (firstCase : (supposing s firstLevel firstLabel first).obligation.Valid policy)
    (secondCase : (supposing s secondLevel secondLabel second).obligation.Valid policy)
    (exhaustive : (asserting s (.logic .or first second)).obligation.Valid policy) :
    s.obligation.Valid policy := by
  intro v context
  have supposed : ∀ {level : Nat} {label : String} {condition : Term},
      Holds policy v condition →
      ∀ h ∈ (supposing s level label condition).obligation.hypotheses, Holds policy v h := by
    intro level label condition holds h member
    simp only [supposing, Statement.obligation, List.map_append, List.map_cons,
      List.map_nil, List.mem_append, List.mem_singleton] at member
    rcases member with member | rfl
    · exact context h member
    · exact holds
  rcases holds_or decidedFirst decidedSecond context (exhaustive v context) with holds | holds
  · exact firstCase v (supposed holds)
  · exact secondCase v (supposed holds)

/-- With one assumption, the components tree has the leaves of the one-assumption tree. -/
theorem sufficesComponents_singleton_leaves {s : Statement} {premise conclusion : Term}
    {justification rest : Tree} :
    (Tree.sufficesComponents [premise] conclusion justification rest).leaves s =
      (Tree.sufficesSequent premise conclusion justification rest).leaves s := by
  simp only [Tree.leaves, assumingComponents, openingComponents,
    ← assumingSequent_eq_assumingSequents]
  rfl

/-- With one assumption, the components tree has the scoped leaves of the one-assumption tree. -/
theorem sufficesComponents_singleton_scoped {s : Statement} {premise conclusion : Term}
    {justification rest : Tree} :
    (Tree.sufficesComponents [premise] conclusion justification rest).scoped s =
      (Tree.sufficesSequent premise conclusion justification rest).scoped s := by
  simp only [Tree.scoped, assumingComponents, openingComponents,
    ← assumingSequent_eq_assumingSequents]
  rfl

theorem valid_of_leaves {policy : Policy.{u}} :
    ∀ (tree : Tree) (s : Statement), (∀ leaf ∈ tree.leaves s, leaf.Valid policy) →
      s.obligation.Valid policy
  | .leaf citations, s, valid => ByOnly.valid_statement (valid _ (List.mem_singleton_self _))
  | .plain citations, s, valid => ByOnly.valid_statement (valid _ (List.mem_singleton_self _))
  | .step level label formula proof rest, s, valid => by
    have established := valid_of_leaves proof (asserting s formula)
      fun leaf member => valid leaf (List.mem_append_left _ member)
    have closed := valid_of_leaves rest (after s level label formula)
      fun leaf member => valid leaf (List.mem_append_right _ member)
    intro v context
    apply closed v
    intro h member
    simp only [after, Statement.obligation, List.map_append, List.map_cons,
      List.map_nil, List.mem_append, List.mem_singleton] at member
    rcases member with member | rfl
    · exact context h member
    · exact established v context
  | .suffices formula justification rest, s, valid =>
    valid_of_suffices
      (valid_of_leaves justification (assuming s formula)
        fun leaf member => valid leaf (List.mem_append_left _ member))
      (valid_of_leaves rest (asserting s formula)
        fun leaf member => valid leaf (List.mem_append_right _ member))
  | .sufficesSequent premise conclusion justification rest, s, valid =>
    valid_of_sufficesSequent
      (valid_of_leaves justification (assumingSequent s premise conclusion)
        fun leaf member => valid leaf (List.mem_append_left _ member))
      (valid_of_leaves rest (opening s premise conclusion)
        fun leaf member => valid leaf (List.mem_append_right _ member))
  | .sufficesComponents premises conclusion justification rest, s, valid =>
    valid_of_componentsCut (origin := .sufficient) (tag := .assumed)
      (valid_of_leaves justification (assumingComponents s premises conclusion)
        fun leaf member => valid leaf (List.mem_append_left _ member))
      (valid_of_leaves rest (openingComponents s premises conclusion)
        fun leaf member => valid leaf (List.mem_append_right _ member))
  | .caseOf level label condition proof rest, s, valid =>
    valid_of_caseOf
      (valid_of_leaves proof (supposing s level label condition)
        fun leaf member => valid leaf (List.mem_append_left _ member))
      (valid_of_leaves rest (branching s level label condition)
        fun leaf member => valid leaf (List.mem_append_right _ member))
  | .have fact justification rest, s, valid =>
    valid_of_have
      (valid_of_leaves justification (justifying s fact)
        fun leaf member => valid leaf (List.mem_append_left _ member))
      (valid_of_leaves rest (having s fact)
        fun leaf member => valid leaf (List.mem_append_right _ member))
  | .namedHave level label fact justification rest, s, valid =>
    valid_of_namedHave
      (valid_of_leaves justification (sequencing s level label fact)
        fun leaf member => valid leaf (List.mem_append_left _ member))
      (valid_of_leaves rest (naming s level label fact)
        fun leaf member => valid leaf (List.mem_append_right _ member))
  | .exactHave fact justification rest, s, valid =>
    valid_of_exactHave
      (valid_of_leaves justification (exactJustifying s fact)
        fun leaf member => valid leaf (List.mem_append_left _ member))
      (valid_of_leaves rest (exactHaving s fact)
        fun leaf member => valid leaf (List.mem_append_right _ member))
  | .namedHad level label fact justification rest, s, valid =>
    valid_of_namedHad
      (valid_of_leaves justification (sequencing s level label fact)
        fun leaf member => valid leaf (List.mem_append_left _ member))
      (valid_of_leaves rest (namedHaving s level label fact)
        fun leaf member => valid leaf (List.mem_append_right _ member))
  | .namedSuffices level label formula justification rest, s, valid =>
    valid_of_namedSuffices
      (valid_of_leaves justification (namedAssuming s level label formula)
        fun leaf member => valid leaf (List.mem_append_left _ member))
      (valid_of_leaves rest (asserting s formula)
        fun leaf member => valid leaf (List.mem_append_right _ member))
  | .namedSufficesSequent level label premises conclusion justification rest, s, valid =>
    valid_of_namedSufficesSequent
      (valid_of_leaves justification (namedAssumingSequent s level label premises conclusion)
        fun leaf member => valid leaf (List.mem_append_left _ member))
      (valid_of_leaves rest (namedOpening s level label premises conclusion)
        fun leaf member => valid leaf (List.mem_append_right _ member))

theorem valid_of_scoped {policy : Policy.{u}} :
    ∀ (tree : Tree) (s : Statement), (∀ leaf ∈ tree.scoped s, leaf.Valid policy) →
      s.obligation.Valid policy
  | .leaf _, _, valid => Scoped.valid_statement (valid _ (List.mem_singleton_self _))
  | .plain _, _, valid => Scoped.valid_statement (valid _ (List.mem_singleton_self _))
  | .step level label formula proof rest, s, valid =>
    valid_of_step
      (valid_of_scoped proof (asserting s formula)
        fun leaf member => valid leaf (List.mem_append_left _ member))
      (valid_of_scoped rest (after s level label formula)
        fun leaf member => valid leaf (List.mem_append_right _ member))
  | .suffices formula justification rest, s, valid =>
    valid_of_suffices
      (valid_of_scoped justification (assuming s formula)
        fun leaf member => valid leaf (List.mem_append_left _ member))
      (valid_of_scoped rest (asserting s formula)
        fun leaf member => valid leaf (List.mem_append_right _ member))
  | .sufficesSequent premise conclusion justification rest, s, valid =>
    valid_of_sufficesSequent
      (valid_of_scoped justification (assumingSequent s premise conclusion)
        fun leaf member => valid leaf (List.mem_append_left _ member))
      (valid_of_scoped rest (opening s premise conclusion)
        fun leaf member => valid leaf (List.mem_append_right _ member))
  | .sufficesComponents premises conclusion justification rest, s, valid =>
    valid_of_componentsCut (origin := .sufficient) (tag := .assumed)
      (valid_of_scoped justification (assumingComponents s premises conclusion)
        fun leaf member => valid leaf (List.mem_append_left _ member))
      (valid_of_scoped rest (openingComponents s premises conclusion)
        fun leaf member => valid leaf (List.mem_append_right _ member))
  | .caseOf level label condition proof rest, s, valid =>
    valid_of_caseOf
      (valid_of_scoped proof (supposing s level label condition)
        fun leaf member => valid leaf (List.mem_append_left _ member))
      (valid_of_scoped rest (branching s level label condition)
        fun leaf member => valid leaf (List.mem_append_right _ member))
  | .have fact justification rest, s, valid =>
    valid_of_have
      (valid_of_scoped justification (justifying s fact)
        fun leaf member => valid leaf (List.mem_append_left _ member))
      (valid_of_scoped rest (having s fact)
        fun leaf member => valid leaf (List.mem_append_right _ member))
  | .namedHave level label fact justification rest, s, valid =>
    valid_of_namedHave
      (valid_of_scoped justification (sequencing s level label fact)
        fun leaf member => valid leaf (List.mem_append_left _ member))
      (valid_of_scoped rest (naming s level label fact)
        fun leaf member => valid leaf (List.mem_append_right _ member))
  | .exactHave fact justification rest, s, valid =>
    valid_of_exactHave
      (valid_of_scoped justification (exactJustifying s fact)
        fun leaf member => valid leaf (List.mem_append_left _ member))
      (valid_of_scoped rest (exactHaving s fact)
        fun leaf member => valid leaf (List.mem_append_right _ member))
  | .namedHad level label fact justification rest, s, valid =>
    valid_of_namedHad
      (valid_of_scoped justification (sequencing s level label fact)
        fun leaf member => valid leaf (List.mem_append_left _ member))
      (valid_of_scoped rest (namedHaving s level label fact)
        fun leaf member => valid leaf (List.mem_append_right _ member))
  | .namedSuffices level label formula justification rest, s, valid =>
    valid_of_namedSuffices
      (valid_of_scoped justification (namedAssuming s level label formula)
        fun leaf member => valid leaf (List.mem_append_left _ member))
      (valid_of_scoped rest (asserting s formula)
        fun leaf member => valid leaf (List.mem_append_right _ member))
  | .namedSufficesSequent level label premises conclusion justification rest, s, valid =>
    valid_of_namedSufficesSequent
      (valid_of_scoped justification (namedAssumingSequent s level label premises conclusion)
        fun leaf member => valid leaf (List.mem_append_left _ member))
      (valid_of_scoped rest (namedOpening s level label premises conclusion)
        fun leaf member => valid leaf (List.mem_append_right _ member))

end Silmaril.Proofs.Logic.Temporal.TLA.Smt.Integer.Steps
