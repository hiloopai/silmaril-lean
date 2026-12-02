module

public import Silmaril.Logic.Milawa.Level11.Fertilize.Defs

/-! The standalone typed source transition for Level 11 DISTRIBUTE-ALL. -/

@[expose] public section

namespace Silmaril.Milawa.Level11.Distribute

inductive Kind where
  | type1
  | type2
  deriving DecidableEq, Repr

def tag : String := "DISTRIBUTE-ALL"

def substitution (name : String) (expr : Term) : Option Fertilize.Extras :=
  if variableName name && !occursFree name expr then some ⟨.var name, expr⟩ else none

def candidate : Kind → Term → Option Fertilize.Extras
  | .type1, .call "NOT" (.cons (.call "EQUAL" (.cons (.var name) (.cons expr .nil))) .nil) =>
    substitution name expr
  | .type2, .call "NOT" (.cons (.call "EQUAL" (.cons expr (.cons (.var name) .nil))) .nil) =>
    substitution name expr
  | _, _ => none

def Kind.literal (kind : Kind) (extra : Fertilize.Extras) : Term :=
  match kind with
  | .type1 => Fertilize.negativeEquality extra.target extra.replacement
  | .type2 => Fertilize.negativeEquality extra.replacement extra.target

def Candidate (kind : Kind) (literal : Term) (extra : Fertilize.Extras) : Prop :=
  ∃ name expr, extra = ⟨.var name, expr⟩ ∧ literal = kind.literal extra ∧
    variableName name = true ∧ occursFree name expr = false

def firstOfKind (kind : Kind) (clause : Clause) : Option Fertilize.Extras :=
  clause.findSome? (candidate kind)

def First (kind : Kind) (clause : Clause) (extra : Fertilize.Extras) : Prop :=
  ∃ before literal after, clause = before ++ literal :: after ∧ Candidate kind literal extra ∧
    ∀ earlier ∈ before, candidate kind earlier = none

/-- The source scans the entire clause for type 1 before it tries type 2. -/
def select (clause : Clause) : Option Fertilize.Extras :=
  firstOfKind .type1 clause <|> firstOfKind .type2 clause

def Selection (clause : Clause) (extra : Fertilize.Extras) : Prop :=
  First .type1 clause extra ∨
    (∀ literal ∈ clause, candidate .type1 literal = none) ∧ First .type2 clause extra

def replaceClause (extra : Fertilize.Extras) (clause : Clause) : Clause :=
  clause.map (replaceTerm extra.target extra.replacement)

def distributeClause (clause : Clause) : Clause :=
  match select clause with
  | none => clause
  | some extra => replaceClause extra clause

def distributeGoals (goals : Goals) : Goals := goals.map distributeClause

/-- The source's clause predicates allow a final atom. A successful
replacement ends in NIL, while a clause with no selection keeps its atom. -/
inductive Tail where
  | symbol (name : String)
  | nat (value : Nat)
  deriving DecidableEq, Repr

def Tail.nil : Tail := .symbol "NIL"

structure ClauseSpine where
  terms : Clause
  tail : Tail := Tail.nil
  deriving DecidableEq, Repr

abbrev GoalSpines := List ClauseSpine

def terms (goals : GoalSpines) : Goals := goals.map ClauseSpine.terms

def ofGoals (goals : Goals) : GoalSpines := goals.map fun clause => ⟨clause, Tail.nil⟩

def distributeSpine (clause : ClauseSpine) : ClauseSpine :=
  match select clause.terms with
  | none => clause
  | some extra => ⟨replaceClause extra clause.terms, Tail.nil⟩

def distribute (goals : GoalSpines) : GoalSpines := goals.map distributeSpine

/-- The source tactic constructor refuses an empty or unchanged vector. -/
def advance (old : GoalSpines) : Option GoalSpines :=
  let next := distribute old
  if old.isEmpty || old == next then none else some next

/-- The local record recognizer, under the source's skeleton-shape premise. -/
def sourceOk (method : String) (extras : Object) (old current : GoalSpines) : Bool :=
  method == tag && extras == .nil && current == distribute old

def SourceGuard (method : String) (extras : Object) (old current : GoalSpines) : Prop :=
  method = tag ∧ extras = .nil ∧ current = distribute old

/-- Both source branches depend on the exact `tactic.fertilize-bldr` table. -/
abbrev sourceAxioms := Fertilize.sourceAxioms
abbrev sourceTheorems := Fertilize.sourceTheorems
abbrev Environment := Fertilize.Environment
abbrev builderOk := Fertilize.builderOk

end Silmaril.Milawa.Level11.Distribute
