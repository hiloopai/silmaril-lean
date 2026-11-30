module

public import Silmaril.Logic.Milawa.Defs

/-!
# Schematic Level 2 rules

Patterns bind whole formulas. A repeated variable requires structural equality.
The recipes use ordered input appeals and only the five propositional Level 1 rules.
-/

@[expose] public section

namespace Silmaril.Milawa.Level2

inductive Pattern where
  | var (index : Nat)
  | neg (arg : Pattern)
  | disj (left right : Pattern)
  deriving DecidableEq, Repr

abbrev Bindings := List (Nat × Formula)

def Pattern.matchFormula (bindings : Bindings) : Pattern → Formula → Option Bindings
  | .var index, formula =>
    match bindings.lookup index with
    | none => some ((index, formula) :: bindings)
    | some previous => if previous = formula then some bindings else none
  | .neg arg, .pnot formula => arg.matchFormula bindings formula
  | .disj left right, .por a b => do
    let bindings ← left.matchFormula bindings a
    right.matchFormula bindings b
  | _, _ => none

def Pattern.instantiate (bindings : Bindings) : Pattern → Option Formula
  | .var index => bindings.lookup index
  | .neg arg => return .pnot (← arg.instantiate bindings)
  | .disj left right => return .por (← left.instantiate bindings) (← right.instantiate bindings)

def matchPremises (bindings : Bindings) : List Pattern → List Formula → Option Bindings
  | [], [] => some bindings
  | pat :: pats, formula :: formulas => do
    let bindings ← pat.matchFormula bindings formula
    matchPremises bindings pats formulas
  | _, _ => none

inductive PropositionalRule where
  | schema | expansion | contraction | associativity | cut
  deriving Repr

def PropositionalRule.method : PropositionalRule → Method
  | .schema => .propositionalSchema
  | .expansion => .expansion
  | .contraction => .contraction
  | .associativity => .associativity
  | .cut => .cut

inductive Recipe where
  | input (index : Nat)
  | step (rule : PropositionalRule) (result : Pattern) (premises : List Recipe)
  deriving Repr

mutual
  def Recipe.build (bindings : Bindings) (inputs : List Appeal) : Recipe → Option Appeal
    | .input index => inputs[index]?
    | .step rule result premises => do
      let formula ← result.instantiate bindings
      return .node rule.method formula (← buildList bindings inputs premises) none

  def Recipe.buildList (bindings : Bindings) (inputs : List Appeal) :
      List Recipe → Option (List Appeal)
    | [] => some []
    | p :: ps => return (← p.build bindings inputs) :: (← buildList bindings inputs ps)
end

structure Rule where
  name : String
  result : Pattern
  premises : List Pattern
  /-- The `:from` formula arguments whose arities the source recognizer checks. -/
  supplied : List Pattern
  recipe : Recipe
  deriving Repr

def Rule.matchStepWithArity (rule : Rule) (arity : String → Nat → Bool) (result : Formula)
    (premises : List Formula) (extras : Option Substitution) : Option Bindings := do
  if extras.isSome then none else
    let bindings ← rule.result.matchFormula [] result
    let bindings ← matchPremises bindings rule.premises premises
    let supplied ← rule.supplied.mapM (Pattern.instantiate bindings)
    if supplied.all (Formula.wellFormed arity) then
      some bindings
    else none

def Rule.matchStep (rule : Rule) (ctx : Context) :
    Formula → List Formula → Option Substitution → Option Bindings :=
  rule.matchStepWithArity (fun name count => ctx.arities.lookup name == some count)

end Silmaril.Milawa.Level2
