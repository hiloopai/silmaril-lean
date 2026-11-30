module

public import Silmaril.Logic.Egg.Core.Replay.Defs
public import Silmaril.Logic.Smt.Uflia.Defs

/-! Ground equality over typed uninterpreted applications, checked by Egg replay. -/

@[expose] public section

namespace Silmaril.Logic.Smt.Euf

open Silmaril.Logic.Institution.Examples
open Silmaril.Logic.Egg

variable {U : Type} {A : Uflia.Signature U}

/-- Keep the SMT sorts and the complete ordered profiles of its UF symbols. -/
abbrev signature (A : Uflia.Signature U) : Core.Signature :=
  ⟨Uflia.SortCode U, A.operations⟩

abbrev Term (A : Uflia.Signature U) := EQ.Term (signature A) Fin.elim0
abbrev Atom (A : Uflia.Signature U) := Core.Equality (signature A) Fin.elim0
abbrev OpMatch (A : Uflia.Signature U) := Core.Replay.OpMatch (signature A)

/-- Embed a replay term into the existing SMT evaluator. Constants are nullary UF symbols. -/
def Term.toSmt : {s : Uflia.SortCode U} → Term A s → Uflia.Term A s
  | _, .var i => i.elim0
  | _, .app op args => .app (.uf op) (fun i => toSmt (args i))

def Atom.toSmt (e : Atom A) : Uflia.Formula A :=
  .app (.eq e.sort) (Fin.cases (Term.toSmt e.lhs) (fun _ => Term.toSmt e.rhs))

def Atom.toSmtDisequality (e : Atom A) : Uflia.Formula A :=
  .app .not (fun _ => e.toSmt)

/-- Every subterm has a user sort, including arguments to a user-valued operation. -/
def Term.UsesUserSorts : {s : Uflia.SortCode U} → Term A s → Prop
  | _, .var i => i.elim0
  | s, .app _ args => (∃ u, s = .user u) ∧ ∀ i, UsesUserSorts (args i)

def Atom.UsesUserSorts (e : Atom A) : Prop :=
  Term.UsesUserSorts e.lhs ∧ Term.UsesUserSorts e.rhs

/-- Each asserted equality supplies one unguarded ground rule, in input order. -/
def rules (equalities : List (Atom A)) : List (Core.Rule (signature A)) :=
  equalities.map fun e => ⟨0, Fin.elim0, [], e⟩

/-- Declarative ground congruence closure, using the judgment returned by Egg replay.
Its rewrite steps cite only the supplied ground equations, with no guards. -/
abbrev Closure (equalities : List (Atom A)) {s : Uflia.SortCode U} (a b : Term A s) : Prop :=
  Core.Explanation {r | r ∈ rules equalities} ∅ a b

abbrev Receipt (equalities : List (Atom A)) (s : Uflia.SortCode U) :=
  Core.Replay.Receipt (rules equalities) Fin.elim0 s

/-- Cite an equality from the input list. The remaining receipt constructors
are supplied by Egg, including symmetry, transitivity and congruence. -/
def Receipt.assume {equalities : List (Atom A)} (i : Fin equalities.length) :
    Receipt equalities equalities[i.val].sort := by
  let j : Fin (rules equalities).length := ⟨i.val, by simpa only [rules, List.length_map] using i.isLt⟩
  have entry : (rules equalities).get j = ⟨0, Fin.elim0, [], equalities[i.val]⟩ := by
    simp only [j, rules, List.get_eq_getElem, List.getElem_map]
  have same := congrArg (fun r : Core.Rule (signature A) => r.conclusion.sort) entry
  exact same ▸ Core.Replay.Receipt.rewrite j (by rw [entry]; exact fun k => k.elim0)
    (by rw [entry]; exact fun k => k.elim0)

/-- Replay an equality and bind both derived endpoints to the requested atom. -/
def checkEquality [DecidableEq U] (ops : OpMatch A) {equalities : List (Atom A)}
    (e : Atom A) (receipt : Receipt equalities e.sort) :
    Option (PLift (Core.Explanation {r | r ∈ rules equalities} ∅ e.lhs e.rhs)) :=
  receipt.check ops e.lhs e.rhs

/-- A conjunction of positive equality atoms and negative equality atoms. -/
structure Problem (A : Uflia.Signature U) where
  equalities : List (Atom A)
  disequalities : List (Atom A)

def Problem.toSmt (p : Problem A) : Uflia.Problem A :=
  p.equalities.map Atom.toSmt ++ p.disequalities.map Atom.toSmtDisequality

/-- Pure EUF in the existing SMT semantics. The signature may also contain unused
symbols with interpreted sorts in their profiles. -/
def Problem.UsesUserSorts (p : Problem A) : Prop :=
  ∀ e ∈ p.equalities ++ p.disequalities, e.UsesUserSorts

/-- An input disequality whose endpoints have been identified by congruence closure. -/
def Problem.Collapsed (p : Problem A) : Prop :=
  ∃ e ∈ p.disequalities, Closure p.equalities e.lhs e.rhs

/-- A conflict names an input disequality and supplies a derivation of its positive atom. -/
structure Conflict (p : Problem A) where
  index : Fin p.disequalities.length
  receipt : Receipt p.equalities p.disequalities[index].sort

def checkConflict [DecidableEq U] (ops : OpMatch A) {p : Problem A}
    (c : Conflict p) : Bool :=
  (checkEquality ops p.disequalities[c.index] c.receipt).isSome

end Silmaril.Logic.Smt.Euf
