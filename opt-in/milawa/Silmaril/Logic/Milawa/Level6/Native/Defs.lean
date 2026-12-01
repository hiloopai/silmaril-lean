module

public import Silmaril.Logic.Milawa.Level5.ClauseUpdate.Defs
public import Silmaril.Logic.Milawa.Level4.Defs

public section

namespace Silmaril.Milawa.Level6.Native

open Level3 (Nodes appendNode)
open Level4 (nilTerm notTerm negativeGuts)
open Level5.ClauseUpdate (disjoin literal)

def limsplit : String := "CLAUSE.SIMPLE-LIMSPLIT-BLDR"
def factor : String := "CLAUSE.FACTOR-BLDR"
def inputMethod : String := "SILMARIL.PREMISE"

inductive Payload where
  | limsplit (clause : List Term) (limit : Nat)
  | factor (term : Term) (assignment : List (Term × Bool))

private def complement : Term → Term
  | .call "NOT" (.cons gut .nil) => gut
  | t => notTerm t

private def obvious (term : Term) : Bool :=
  match negativeGuts term, term with
  | some guts, _ => guts == nilTerm
  | none, .quote value => value != .nil
  | _, _ => false

private def trivialBranch (x y : Term) (rest done : List Term) : Bool :=
  let x' := complement x
  let y' := complement y
  obvious x || obvious y || x' == y || rest.contains x' || done.contains x' ||
    rest.contains y' || done.contains y'

/-- Execute the source splitter in its exact order. The structural budget
bounds recursion along a single branch and is independent of the split limit. -/
private def split : Nat → Nat → List Term → List Term → Option (List (List Term))
  | _, 0, todo, done => some [done.reverse ++ todo]
  | _, _ + 1, [], done => some [done]
  | 0, _ + 1, _ :: _, _ => none
  | fuel + 1, limit + 1, head :: rest, done => do
    let negative := negativeGuts head
    let guts := negative.getD head
    if let some inner := negative.bind negativeGuts then
      split fuel (limit + 1) (inner :: rest) done
    else
      match guts with
      | .call "IF" (.cons a (.cons b (.cons c .nil))) =>
        let b := if negative.isSome then notTerm b else b
        let c := if negative.isSome then notTerm c else c
        let notA := notTerm a
        let left := notA :: b :: rest
        let right := a :: c :: rest
        match trivialBranch notA b rest done, trivialBranch a c rest done with
        | true, true => some []
        | true, false => split fuel (limit + 1) right done
        | false, true => split fuel (limit + 1) left done
        | false, false => return (← split fuel limit left done).reverse ++ (← split fuel limit right done)
      | _ => split fuel (limit + 1) rest ((negative.elim head notTerm) :: done)

mutual
  def termWeight : Term → Nat
    | .call _ args => 1 + argumentWeight args
    | _ => 1

  private def argumentWeight : Arguments → Nat
    | .nil => 0
    | .cons head tail => termWeight head + argumentWeight tail
end

/-- Every recursive arm drops at least one node of the remaining syntax
on that branch. The IF node and dropped arm pay for introduced NOT nodes. -/
def splitFrontier (clause : List Term) (limit : Nat) : Option (List (List Term)) :=
  split (clause.foldl (fun n term => n + termWeight term) 0) limit clause []

/-- Any successful traversal has exhausted its syntax before it can reach
the artificial limit. Only the source branching order is used. -/
def unlimitedFrontier (clause : List Term) : Option (List (List Term)) :=
  let fuel := clause.foldl (fun n term => n + termWeight term) 0
  split fuel (fuel + 1) clause []

mutual
  def factorTerm (assignment : List (Term × Bool)) : Term → Term
    | .call "IF" (.cons a (.cons b (.cons c .nil))) =>
      let test := factorTerm assignment a
      match assignment.lookup test with
      | some true => factorTerm assignment b
      | some false => factorTerm assignment c
      | none => Level4.applyTerm "IF" [test, factorTerm assignment b, factorTerm assignment c]
    | .call name args => .call name (factorArguments assignment args)
    | .lambdaApp formals body actuals => .lambdaApp formals body (factorArguments assignment actuals)
    | term => term

  def factorArguments (assignment : List (Term × Bool)) : Arguments → Arguments
    | .nil => .nil
    | .cons head tail => .cons (factorTerm assignment head) (factorArguments assignment tail)
end

private def bindingNegation (binding : Term × Bool) : Formula :=
  let equality := Formula.pequal binding.1 nilTerm
  if binding.2 then equality else .pnot equality

def Payload.guard (arity : String → Nat → Bool) (tag : String) (conclusion : Formula)
    (premises : List Formula) : Payload → Bool
  | .limsplit clause limit =>
    tag == Native.limsplit && clause.all (Term.wellFormed arity) &&
      disjoin (clause.map literal) == some conclusion &&
      ((splitFrontier clause limit).bind (fun cs => cs.mapM (fun c => disjoin (c.map literal)))) ==
        some premises
  | .factor term assignment =>
    tag == Native.factor && premises.isEmpty && term.wellFormed arity &&
      assignment.all (fun binding => binding.1.wellFormed arity) &&
      (disjoin (assignment.map bindingNegation)).any
        (fun hyps => conclusion == .por hyps (.pequal term (factorTerm assignment term)))

structure RecipeExtra where
  input : Option Nat := none
  prior : Level3.Extra := .none

/-- Source-produced predecessor recipes with local ordinal input markers.
Each marker is resolved to a premise of the exact native node being lowered. -/
structure Recipes where
  dag : Level2.Dag := ⟨#[], []⟩
  extras : Array RecipeExtra := #[]

private structure Splice where
  nodes : Nodes
  extras : Array Level3.Extra
  indices : Std.HashMap Nat Nat := {}

private def splice (recipes : Recipes) (premises : List Nat) :
    Nat → Nat → Splice → Option (Nat × Splice)
  | 0, _, _ => none
  | fuel + 1, index, built => do
    if let some output := built.indices[index]? then return (output, built)
    let node ← recipes.dag.nodes[index]?
    if !(node.premises.all (· < index)) then none else
      let payload ← recipes.extras[index]?
      let (output, after) ← match payload.input with
        | some slot => do
          let .none := payload.prior | none
          if node.method != .unsupported inputMethod ||
              !node.premises.isEmpty || node.extras.isSome then none else
            let actual ← premises[slot]?
            if (← built.nodes[actual]?).conclusion == node.conclusion then some (actual, built)
            else none
        | none => do
          let (inputs, after) ← node.premises.foldlM (init := ([], built)) fun (inputs, current) child => do
            let (resolved, next) ← splice recipes premises fuel child current
            return (resolved :: inputs, next)
          let (output, nodes) := appendNode after.nodes node.method node.conclusion inputs.reverse node.extras
          pure (output, { after with nodes, extras := after.extras.push payload.prior })
      return (output, { after with indices := after.indices.insert index output })

/-- Emit the checked claim's recipe once per shared node and per local input
scope. The predecessor checker still validates every emitted step and leaf. -/
def Recipes.emit (recipes : Recipes) (root : Nat) (premises : List Nat)
    (nodes : Nodes) (extras : Array Level3.Extra) : Option (Nat × Nodes × Array Level3.Extra) := do
  let (index, built) ← splice recipes premises (root + 1) root ⟨nodes, extras, {}⟩
  return (index, built.nodes, built.extras)

end Silmaril.Milawa.Level6.Native
