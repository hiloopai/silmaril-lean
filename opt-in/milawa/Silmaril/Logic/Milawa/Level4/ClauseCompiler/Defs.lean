module

public import Silmaril.Logic.Milawa.Level4.Gates.Defs

public section

namespace Silmaril.Milawa.Level4.ClauseCompiler

open Level3 (Nodes appendNode)

local infix:64 " ≐ " => Formula.pequal
local infixr:55 " ⋎ " => Formula.por
local prefix:65 "∼" => Formula.pnot

private def equalTerm (lhs rhs : Term) : Term := applyTerm "EQUAL" [lhs, rhs]
private def ifTerm (condition yes no : Term) : Term := applyTerm "IF" [condition, yes, no]

/-- Pinned `logic.compile-formula`. Both the source order and the literal
constants matter for the predecessor's exact one-premise guard. -/
def compile : Formula → Term
  | .pequal a b => equalTerm a b
  | .pnot p => ifTerm (compile p) nilTerm trueTerm
  | .por p q => ifTerm (compile p) trueTerm (compile q)

/-- The clause of a compiled formula is a singleton. -/
def premise (claim : Formula) : Formula := ∼(compile claim ≐ nilTerm)

def guard (claim : Formula) : List Formula → Bool
  | [child] => child == premise claim
  | _ => false

private def step (nodes : Nodes) (name : String) (claim : Formula) (inputs : List Nat) :
    Nat × Nodes :=
  appendNode nodes (.unsupported name) claim inputs

private def x : Term := .var "X"
private def y : Term := .var "Y"
private def z : Term := .var "Z"

/-- Eliminate a known IF test under one common left disjunct. -/
private def branch (nonNil : Bool) (p : Formula) (test yes no : Term) (input : Nat)
    (nodes : Nodes) : Nat × Nodes :=
  let gate := test ≐ nilTerm
  let output := ifTerm test yes no ≐ if nonNil then yes else no
  let (leaf, nodes) := appendNode nodes .axiom
    (if nonNil then (x ≐ nilTerm) ⋎ (ifTerm x y z ≐ y)
     else ∼(x ≐ nilTerm) ⋎ (ifTerm x y z ≐ z)) []
  let inst := (if nonNil then gate else ∼gate) ⋎ output
  let (instanceProof, nodes) := appendNode nodes .instantiation inst [leaf]
    (some [("X", test), ("Y", yes), ("Z", no)])
  let (expanded, nodes) := appendNode nodes .expansion (p ⋎ inst) [instanceProof]
  let method := if nonNil then "BUILD.DISJOINED-MODUS-PONENS-2"
    else "BUILD.DISJOINED-MODUS-PONENS"
  step nodes method (p ⋎ output) [input, expanded]

private def branchIfEqual (p : Formula) (test yes no : Term) (input : Nat)
    (nodes : Nodes) : Nat × Nodes :=
  let output := ifTerm test yes no ≐ yes
  let (leaf, nodes) := appendNode nodes .theorem (∼(y ≐ z) ⋎ (ifTerm x y z ≐ y)) []
  let inst := ∼(yes ≐ no) ⋎ output
  let (instanceProof, nodes) := appendNode nodes .instantiation inst [leaf]
    (some [("X", test), ("Y", yes), ("Z", no)])
  let (expanded, nodes) := appendNode nodes .expansion (p ⋎ inst) [instanceProof]
  step nodes "BUILD.DISJOINED-MODUS-PONENS" (p ⋎ output) [input, expanded]

/-- Specialize the compiler's two multi-assoc expansions to the ordered pair
of disjuncts. The graph keeps the former conclusion as the common disjunct. -/
private def widen (fromLeft : Bool) (p q equation : Formula) (input : Nat)
    (nodes : Nodes) : Nat × Nodes :=
  let (swapped, nodes) := appendNode nodes .commuteOr (equation ⋎ (if fromLeft then p else q)) [input]
  let method := if fromLeft then "BUILD.DISJOINED-RIGHT-EXPANSION"
    else "BUILD.DISJOINED-LEFT-EXPANSION"
  let (expanded, nodes) := step nodes method (equation ⋎ (p ⋎ q)) [swapped]
  appendNode nodes .commuteOr ((p ⋎ q) ⋎ equation) [expanded]

/-- Build the demanded component of `build.compile-formula` for each syntax
node. Positive produces `¬F ∨ (compile F = T)`; negative produces
`F ∨ (compile F = NIL)`. Indices refer to earlier graph nodes. -/
private def witness (positive : Bool) (f : Formula) (nodes : Nodes) : Term × Nat × Nodes :=
  match f with
  | .pequal a b =>
    let compiled := equalTerm a b
    let gate := (x ≐ y)
    let value := if positive then trueTerm else nilTerm
    let (leaf, nodes) := appendNode nodes .axiom
      ((if positive then ∼gate else gate) ⋎ (equalTerm x y ≐ value)) []
    let (proof, nodes) := appendNode nodes .instantiation
      ((if positive then ∼f else f) ⋎ (compiled ≐ value)) [leaf] (some [("X", a), ("Y", b)])
    (compiled, proof, nodes)
  | .pnot p =>
    let (arg, child, nodes) := witness (!positive) p nodes
    let compiled := ifTerm arg nilTerm trueTerm
    if positive then
      let (branchProof, nodes) := branch false p arg nilTerm trueTerm child nodes
      let (proof, nodes) := step nodes "BUILD.LHS-INSERT-NEG-NEG"
        (∼f ⋎ (compiled ≐ trueTerm)) [branchProof]
      (compiled, proof, nodes)
    else
      let (nonNil, nodes) := step nodes "BUILD.DISJOINED-NOT-NIL-FROM-T" (f ⋎ ∼(arg ≐ nilTerm)) [child]
      let (proof, nodes) := branch true f arg nilTerm trueTerm nonNil nodes
      (compiled, proof, nodes)
  | .por p q =>
    let (lhs, left, nodes) := witness positive p nodes
    let (rhs, right, nodes) := witness positive q nodes
    let compiled := ifTerm lhs trueTerm rhs
    if positive then
      let (nonNil, nodes) := step nodes "BUILD.DISJOINED-NOT-NIL-FROM-T" (∼p ⋎ ∼(lhs ≐ nilTerm)) [left]
      let (first, nodes) := branch true (∼p) lhs trueTerm rhs nonNil nodes
      let (swapped, nodes) := step nodes "BUILD.DISJOINED-COMMUTE-PEQUAL" (∼q ⋎ (trueTerm ≐ rhs)) [right]
      let (second, nodes) := branchIfEqual (∼q) lhs trueTerm rhs swapped nodes
      let (proof, nodes) := step nodes "BUILD.MERGE-IMPLICATIONS" (∼f ⋎ (compiled ≐ trueTerm)) [first, second]
      (compiled, proof, nodes)
    else
      let (branchProof, nodes) := branch false p lhs trueTerm rhs left nodes
      let (first, nodes) := widen true p q (compiled ≐ rhs) branchProof nodes
      let (second, nodes) := widen false p q (rhs ≐ nilTerm) right nodes
      let (proof, nodes) := step nodes "BUILD.DISJOINED-TRANSITIVITY-OF-PEQUAL"
        (f ⋎ (compiled ≐ nilTerm)) [first, second]
      (compiled, proof, nodes)

/-- Source final recipe `compile-formula` (second proof), commute, then
modus ponens 2 with the original singleton-clause proof as its first child. -/
def lower (claim : Formula) (child : Nat) (nodes : Nodes) : Nat × Nodes :=
  let (compiled, tree, nodes) := witness false claim nodes
  let (swapped, nodes) := appendNode nodes .commuteOr ((compiled ≐ nilTerm) ⋎ claim) [tree]
  step nodes "BUILD.MODUS-PONENS-2" claim [child, swapped]

end Silmaril.Milawa.Level4.ClauseCompiler
