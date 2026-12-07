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

end Silmaril.Proofs.Logic.Temporal.TLA.Smt.Integer.Steps
