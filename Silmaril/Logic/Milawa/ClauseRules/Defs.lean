module

public import Silmaril.Logic.Milawa.Builders.Defs

/-! Typed clause factoring from ACL2 8.7 using the shared Milawa syntax. -/

@[expose] public section

namespace Silmaril.Milawa.ClauseRules

open Builders

/-- The cons spine of a source assignment. The value records whether its cdr is
non-NIL. Repeated keys are legal, and lookup uses the first binding. -/
abbrev Assignment := List (Term × Bool)

def bindingNegation (entry : Term × Bool) : Formula :=
  if entry.2 then .pequal entry.1 nilTerm else literal entry.1

def assignmentDisjunction : Assignment → Option Disjunction
  | [] => none
  | entry :: rest => some (Disjunction.ofList (bindingNegation entry) (rest.map bindingNegation))

def factorCall (assignment : Assignment) (name : String) (args : Arguments) : Term :=
  match name, args with
  | "IF", .cons test (.cons yes (.cons no .nil)) =>
    match assignment.lookup test with
    | some true => yes
    | some false => no
    | none => ifTerm test yes no
  | _, _ => .call name args

mutual
  /-- Factor each argument structurally. In an IF, lookup tests the factored
  test and selects one of the factored arms when a binding exists. -/
  def factor (assignment : Assignment) : Term → Term
    | .call name args => factorCall assignment name (factorArgs assignment args)
    | .lambda formals body actuals => .lambda formals body (factorArgs assignment actuals)
    | term => term

  def factorArgs (assignment : Assignment) : Arguments → Arguments
    | .nil => .nil
    | .cons a rest => .cons (factor assignment a) (factorArgs assignment rest)
end

def factorFormula (term : Term) (assignment : Assignment) : Option Formula :=
  (assignmentDisjunction assignment).map
    (fun tree => .por tree.formula (.pequal term (factor assignment term)))

structure FactorExtras where
  term : Term
  assignment : Assignment

/-- The typed FACTOR-BLDR local guard. The decoder uses none for a malformed
extras tuple or map entry. The outer level's arity and membership gates
provide the additional proof context. -/
def factorCheck (ctx : Context) (method : String) (claim : Formula)
    (children : List Formula) (extras : Option FactorExtras) : Bool :=
  method == "CLAUSE.FACTOR-BLDR" && children.isEmpty &&
  match extras with
  | none => false
  | some e =>
    e.term.wellFormed ctx.hasArity (fun _ => true) &&
      e.assignment.all (fun entry => entry.1.wellFormed ctx.hasArity (fun _ => true)) &&
      decide (factorFormula e.term e.assignment = some claim)

/-- The explicit source context entries used by the portable factor witness. -/
structure FactorBasis (ctx : Context) : Prop extends EqualityBasis ctx where
  ifNil : Source.ifNil ∈ ctx.axioms
  ifNotNil : Source.ifNotNil ∈ ctx.axioms

end Silmaril.Milawa.ClauseRules
