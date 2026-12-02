module

public import Silmaril.Logic.Milawa.Level1.Defs

/-! The local guard of ACL2 8.7 Milawa's `CLAUSE.LIMSPLIT-CUTOFF-BLDR-NICE`. -/

@[expose] public section

namespace Silmaril.Milawa.Level4.LimsplitCutoff

def methodName : String := "CLAUSE.LIMSPLIT-CUTOFF-BLDR-NICE"

/-- The two extras fields use term-list cons spines. The source tests whether
`todo` ends in NIL and ignores the final atom of `done`. -/
structure Extras where
  todo : List Term
  done : List Term
  todoProper : Bool := true

/-- The typed view of a local step. `none` represents extras that are not a
proper pair of term-list spines. Premises are immediate child conclusions. -/
structure Input where
  method : String
  claim : Formula
  premises : List Formula
  extras : Option Extras

/-- The clause literal for a term is its inequality with quoted NIL. -/
def literal (t : Term) : Formula := .pnot (.pequal t (.quote .nil))

/-- In the source the empty clause has no formula. -/
def clauseFormula : List Term → Option Formula
  | [] => none
  | t :: ts => some (Level1.disjoin (literal t) (ts.map literal))

/-- With both lists present, keep the todo and done disjunctions as two
separately associated operands of the result. -/
def splitGoal (todo done : List Term) : Option Formula :=
  match clauseFormula todo, clauseFormula done with
  | some a, some b => some (.por a b)
  | some a, none => some a
  | none, b => b

/-- The local dispatcher test uses syntax and exact formula equality. Recursive
child checking belongs to the surrounding level. -/
def sourceOk (input : Input) : Bool :=
  match input.extras, input.premises with
  | some e, [child] =>
    input.method == methodName && e.todoProper &&
      e.todo.all Term.syntaxOk && e.done.all Term.syntaxOk &&
      (!e.todo.isEmpty || !e.done.isEmpty) &&
      splitGoal e.todo e.done == some input.claim &&
      clauseFormula (e.done.reverse ++ e.todo) == some child
  | _, _ => false

/-- The local source conditions on the typed appeal view. -/
def SourceGuard (input : Input) : Prop :=
  ∃ e child, input.extras = some e ∧ input.premises = [child] ∧
    input.method = methodName ∧ e.todoProper = true ∧
    (∀ t ∈ e.todo, t.syntaxOk = true) ∧ (∀ t ∈ e.done, t.syntaxOk = true) ∧
    (e.todo ≠ [] ∨ e.done ≠ []) ∧
    splitGoal e.todo e.done = some input.claim ∧
    clauseFormula (e.done.reverse ++ e.todo) = some child

end Silmaril.Milawa.Level4.LimsplitCutoff
