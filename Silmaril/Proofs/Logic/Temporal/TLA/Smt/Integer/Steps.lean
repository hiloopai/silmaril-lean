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

/-- The `SUFFICES ASSUME H PROVE F` cut: the goal under the context and the conditional, and
`F` under the context and `H`, give the goal under the context. -/
theorem valid_of_sufficesSequent {policy : Policy.{u}} {s : Statement} {premise conclusion : Term}
    (justification : (assumingSequent s premise conclusion).obligation.Valid policy)
    (continuation : (opening s premise conclusion).obligation.Valid policy) :
    s.obligation.Valid policy := by
  intro v context
  apply justification v
  intro h member
  by_cases decided : decides s premise = true
  · simp only [assumingSequent, decided, ite_true, Statement.obligation, List.map_append,
      List.map_cons, List.map_nil, List.mem_append, List.mem_singleton] at member
    rcases member with member | rfl
    · exact context h member
    · refine holds_conditional decided context fun opened => continuation v ?_
      intro h' member'
      simp only [opening, Statement.obligation, List.map_append, List.map_cons,
        List.map_nil, List.mem_append, List.mem_singleton] at member'
      rcases member' with member' | rfl
      · exact context h' member'
      · exact opened
  · simp only [assumingSequent, decided, Bool.false_eq_true, ite_false] at member
    exact context h member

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

end Silmaril.Proofs.Logic.Temporal.TLA.Smt.Integer.Steps
