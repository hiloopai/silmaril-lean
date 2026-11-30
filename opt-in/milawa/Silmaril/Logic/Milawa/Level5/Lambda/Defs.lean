module

public import Silmaril.Logic.Milawa.Level4.Gates.Defs

public section

namespace Silmaril.Milawa.Level5.Lambda

open Level2 (DagNode)
open Level3 (Nodes appendNode)

def variant : String → Option Bool
  | "BUILD.LAMBDA-PEQUAL-BY-ARGS" => some false
  | "BUILD.DISJOINED-LAMBDA-PEQUAL-BY-ARGS" => some true
  | _ => none

private def under (left : Option Formula) (claim : Formula) : Formula :=
  left.elim claim (fun p => .por p claim)

private structure Argument where
  lhs : Term
  rhs : Term
  index : Nat

private def Argument.claim (arg : Argument) : Formula := .pequal arg.lhs arg.rhs

private def Argument.read (left : Option Formula) (index : Nat) (claim : Formula) : Option Argument :=
  match left, claim with
  | none, .pequal a b => some ⟨a, b, index⟩
  | some left, .por p (.pequal a b) => if p == left then some ⟨a, b, index⟩ else none
  | _, _ => none

private def expand (left : Option Formula) (claim : Formula) (proof : Nat) (nodes : Nodes) :
    Nat × Nodes :=
  match left with
  | none => (proof, nodes)
  | some p => appendNode nodes .expansion (.por p claim) [proof]

private def reflexivity (left : Option Formula) (term : Term) (nodes : Nodes) : Argument × Nodes :=
  let claim := Formula.pequal term term
  let (proof, nodes) := appendNode nodes (.unsupported "BUILD.REFLEXIVITY") claim []
  let (proof, nodes) := expand left claim proof nodes
  (⟨term, term, proof⟩, nodes)

private def congruence (left : Option Formula) (name : String) (actuals : List Argument)
    (nodes : Nodes) : Argument × Nodes := Id.run do
  let lhs := Term.call name (.ofList (actuals.map Argument.lhs))
  let rhs := Term.call name (.ofList (actuals.map Argument.rhs))
  let claim := Formula.pequal lhs rhs
  let equalities := actuals.map Argument.claim
  let tails := equalities.scanr (fun eq rest => .por (.pnot eq) rest) claim
  let (base, nodes) := appendNode nodes .functionalEquality (tails.headD claim) []
  let (base, nodes) := expand left (tails.headD claim) base nodes
  let rule := if left.isSome then "BUILD.DISJOINED-MODUS-PONENS" else "BUILD.MODUS-PONENS"
  let (last, nodes) := (actuals.zip (tails.drop 1)).foldl
    (fun (current, built) (arg, tail) =>
      appendNode built (.unsupported rule) (under left tail) [arg.index, current])
    (base, nodes)
  return (⟨lhs, rhs, last⟩, nodes)

private def application (formals : List String) (body : Term)
    (actuals : List Argument) : Term × Term :=
  (.lambdaApp formals body (.ofList (actuals.map Argument.lhs)),
   .lambdaApp formals body (.ofList (actuals.map Argument.rhs)))

/-- Two beta reductions around the recursively proved equality of substitutions. -/
private def compose (left : Option Formula) (lhs rhs : Term) (middle : Argument)
    (nodes : Nodes) : Argument × Nodes :=
  let first := Formula.pequal lhs middle.lhs
  let (betaLeft, nodes) := appendNode nodes .betaReduction first []
  let (betaLeft, nodes) := expand left first betaLeft nodes
  let trans := if left.isSome then "BUILD.DISJOINED-TRANSITIVITY-OF-PEQUAL"
    else "BUILD.TRANSITIVITY-OF-PEQUAL"
  let (half, nodes) := appendNode nodes (.unsupported trans)
    (under left (.pequal lhs middle.rhs)) [betaLeft, middle.index]
  let (betaRight, nodes) := appendNode nodes .betaReduction (.pequal rhs middle.rhs) []
  let reversed := Formula.pequal middle.rhs rhs
  let (commuted, nodes) := appendNode nodes (.unsupported "BUILD.COMMUTE-PEQUAL") reversed [betaRight]
  let (commuted, nodes) := expand left reversed commuted nodes
  let (root, nodes) := appendNode nodes (.unsupported trans)
    (under left (.pequal lhs rhs)) [half, commuted]
  (⟨lhs, rhs, root⟩, nodes)

mutual
  /-- The environment associates each formal with its exact pair and ordered proof reference.
  A nested lambda introduces a fresh environment for its closed body. -/
  private def substitute (left : Option Formula) (bindings : List (String × Argument)) :
      Term → Nodes → Option (Argument × Nodes)
    | term, nodes => do
      match term with
      | .var name => return (← bindings.lookup name, nodes)
      | .quote _ => return reflexivity left term nodes
      | .call name actuals =>
        let (args, nodes) ← substituteArgs left bindings actuals nodes
        return congruence left name args nodes
      | .lambdaApp formals body actuals =>
        let (args, nodes) ← substituteArgs left bindings actuals nodes
        let (lhs, rhs) := application formals body args
        if lhs == rhs then return reflexivity left lhs nodes
        else
          let (middle, nodes) ← substitute left (formals.zip args) body nodes
          return compose left lhs rhs middle nodes

  private def substituteArgs (left : Option Formula) (bindings : List (String × Argument)) :
      Arguments → Nodes → Option (List Argument × Nodes)
    | .nil, nodes => some ([], nodes)
    | .cons head tail, nodes => do
      let (head, nodes) ← substitute left bindings head nodes
      let (tail, nodes) ← substituteArgs left bindings tail nodes
      return (head :: tail, nodes)
end

/-- Check the source guard before constructing a proof. The caller checks all emitted
nodes, including both beta claims, and compares the root to the unchanged claim. -/
def lower (arity : String → Nat → Bool) (disjoined : Bool) (formals : List String) (body : Term)
    (claim : Formula) (inputs : List Nat) (nodes : Nodes) : Option (Nat × Nodes) := do
  let left ← if disjoined then
    match claim with
    | .por p _ => if p.wellFormed arity then some (some p) else none
    | _ => none
    else some none
  let actuals ← inputs.mapM fun i => do
    Argument.read left i (← nodes[i]?).conclusion
  let (lhs, rhs) := application formals body actuals
  if !lambdaBinderValid formals body (.ofList (actuals.map Argument.lhs)) ||
      !body.wellFormed arity || claim != under left (.pequal lhs rhs) then none
  else
    let (result, nodes) ← if lhs == rhs then some (reflexivity left lhs nodes)
      else do
        let (middle, nodes) ← substitute left (formals.zip actuals) body nodes
        pure (compose left lhs rhs middle nodes)
    return (result.index, nodes)

end Silmaril.Milawa.Level5.Lambda
