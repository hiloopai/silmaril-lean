module

public import Silmaril.Logic.Milawa.Level1.Defs

/-!
# Milawa Level 2 propositional clauses

The patterns stand for whole object-language formulas. An appeal uses the
shared Level 1 representation with the new tags in its unsupported case.
-/

@[expose] public section

namespace Silmaril.Milawa.Level2

inductive Pattern where
  | var (index : Nat)
  | neg (arg : Pattern)
  | disj (left right : Pattern)
  deriving DecidableEq, Repr

def Pattern.substitute (env : Nat → Formula) : Pattern → Formula
  | .var index => env index
  | .neg arg => .pnot (substitute env arg)
  | .disj left right => .por (substitute env left) (substitute env right)

def Pattern.variables : Pattern → List Nat
  | .var index => [index]
  | .neg arg => variables arg
  | .disj left right => variables left ++ variables right

abbrev Bindings := List (Nat × Formula)

def Pattern.capture : Pattern → Formula → Option Bindings
  | .var index, formula => some [(index, formula)]
  | .neg arg, .pnot formula => capture arg formula
  | .disj left right, .por a b => return (← capture left a) ++ (← capture right b)
  | _, _ => none

def captureList : List Pattern → List Formula → Option Bindings
  | [], [] => some []
  | pat :: pats, f :: fs => return (← pat.capture f) ++ (← captureList pats fs)
  | _, _ => none

def Bindings.environment (bindings : Bindings) (fallback : Formula) : Nat → Formula :=
  fun index => (bindings.lookup index).getD fallback

inductive Primitive where
  | schema | expansion | contraction | associativity | cut
  deriving Repr

def Primitive.method : Primitive → Level1.Method
  | .schema => .propositionalSchema
  | .expansion => .expansion
  | .contraction => .contraction
  | .associativity => .associativity
  | .cut => .cut

/-- Check the five Level 1 propositional shapes on symbolic formulas. -/
def Primitive.matches : Primitive → Pattern → List Pattern → Bool
  | .schema, .disj (.neg a) b, [] => decide (a = b)
  | .expansion, .disj _ b, [p] => decide (b = p)
  | .contraction, f, [.disj a b] => decide (a = f ∧ b = f)
  | .associativity, .disj (.disj a b) c, [.disj x (.disj y z)] => decide (a = x ∧ b = y ∧ c = z)
  | .cut, .disj b c, [.disj a x, .disj (.neg a') y] => decide (a = a' ∧ b = x ∧ c = y)
  | _, _, _ => false

inductive Recipe where
  | input (index : Nat)
  | step (rule : Primitive) (result : Pattern) (premises : List Recipe)
  deriving Repr

mutual
  /-- Check the recipe symbolically, including the source of each arity check. -/
  def Recipe.check (inputs : List Pattern) (scope : List Nat) : Recipe → Option Pattern
    | .input index => inputs[index]?
    | .step rule result children => do
      let premises ← checkList inputs scope children
      if result.variables.all (scope.contains ·) && rule.matches result premises then
        some result
      else none

  def Recipe.checkList (inputs : List Pattern) (scope : List Nat) :
      List Recipe → Option (List Pattern)
    | [] => some []
    | r :: rs => return (← r.check inputs scope) :: (← checkList inputs scope rs)
  /-- Substitute the matched formulas and insert the already reduced child appeals. -/
  def Recipe.expand (env : Nat → Formula) (inputs : List Level1.Appeal) :
      Recipe → Option Level1.Appeal
    | .input index => inputs[index]?
    | .step rule result children => do
      let premises ← expandList env inputs children
      return .node rule.method (result.substitute env) premises .none

  def Recipe.expandList (env : Nat → Formula) (inputs : List Level1.Appeal) :
      List Recipe → Option (List Level1.Appeal)
    | [] => some []
    | r :: rs => return (← r.expand env inputs) :: (← expandList env inputs rs)
end

structure Rule where
  name : String
  result : Pattern
  premises : List Pattern
  /-- New formula variables from the source recognizer's :from clauses. -/
  supplied : List Nat
  recipe : Recipe
  deriving Repr

def Rule.scope (rule : Rule) : List Nat :=
  rule.premises.flatMap Pattern.variables ++ rule.supplied

def Rule.certified (rule : Rule) : Bool :=
  rule.supplied.all (rule.result.variables.contains ·) &&
    decide (rule.recipe.check rule.premises rule.scope = some rule.result)

/-- The restrictions imposed by the generated recognizer on a well-shaped source appeal. -/
def Rule.SourceAccepts (rule : Rule) (ctx : Context) (method : String)
    (result : Formula) (premises : List Formula) (nilExtras : Bool) : Prop :=
  method = rule.name ∧ nilExtras = true ∧
    ∃ env : Nat → Formula, rule.result.substitute env = result ∧
      rule.premises.map (Pattern.substitute env) = premises ∧
      ∀ i ∈ rule.supplied, (env i).wellFormed ctx.hasArity = true

/-- Match the generated local guard and return its formula bindings. -/
def Rule.matchStep (rule : Rule) (ctx : Context) (method : String)
    (result : Formula) (premises : List Formula) (nilExtras : Bool) : Option (Nat → Formula) := do
  if method != rule.name || !nilExtras then none else
    let bindings ← captureList (rule.result :: rule.premises) (result :: premises)
    let env := bindings.environment result
    if (bindings.all fun (index, formula) => decide (env index = formula)) &&
        rule.supplied.all (fun i => (env i).wellFormed ctx.hasArity) then
      some env
    else none

def Rule.check (rule : Rule) (ctx : Context) (method : String)
    (result : Formula) (premises : List Formula) (nilExtras : Bool) : Bool :=
  (rule.matchStep ctx method result premises nilExtras).isSome

end Silmaril.Milawa.Level2
