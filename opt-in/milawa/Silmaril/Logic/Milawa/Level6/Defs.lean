module

public import Silmaril.Logic.Milawa.Level5.Defs

public section

namespace Silmaril.Milawa.Level6

open Level2 (DagNode)
open Level3 (Nodes appendNode)
open Level5.ClauseUpdate (disjoin literal)

def simpleSplit : String := "CLAUSE.SIMPLE-SPLIT-BLDR"

def dispatcher : List String :=
  [simpleSplit, "CLAUSE.SIMPLE-LIMSPLIT-BLDR", "CLAUSE.FACTOR-BLDR"]

def fallback : String := "LEVEL5.STEP-OKP"

private def isIf : Term → Bool
  | .call "IF" (.cons _ (.cons _ (.cons _ .nil))) => true
  | _ => false

/-- The ordinary and negative default arms of the pinned splitter. A term
requiring a conditional branch or double-negation elimination leaves this slice. -/
private def normalize (term : Term) : Option Term :=
  match Level4.negativeGuts term with
  | some guts =>
    if isIf guts || (Level4.negativeGuts guts).isSome then none else some (Level4.notTerm guts)
  | none => if isIf term then none else some term

private def splitPlan (arity : String → Nat → Bool) (clause : List Term) (claim : Formula)
    (inputs : List Formula) : Option (List Term) := do
  let normalized ← clause.mapM normalize
  let before ← disjoin (normalized.reverse.map literal)
  if clause.all (Term.wellFormed arity) && disjoin (clause.map literal) == some claim &&
      inputs == [before] then some normalized
  else none

def simpleSplitGuard (arity : String → Nat → Bool) (clause : List Term) (claim : Formula)
    (inputs : List Formula) : Bool :=
  (splitPlan arity clause claim inputs).isSome

private def lowerSplit (arity : String → Nat → Bool) (clause : List Term) (claim : Formula)
    (inputs : List Nat) (nodes : Nodes) : Option (Nat × Nodes) := do
  let [child] := inputs | none
  let before := (← nodes[child]?).conclusion
  let normalized ← splitPlan arity clause claim [before]
  let target ← disjoin (normalized.map literal)
  let (reordered, nodes) ← if before == target then some (child, nodes) else
    Level3.Variadic.lower .genericSubset arity target [child]
      (.subset (normalized.reverse.map literal) (normalized.map literal)) nodes
  if target == claim then return (reordered, nodes)
  let (equalities, nodes) := (clause.zip normalized).foldl (init := ([], nodes))
    fun (proofs, built) (original, normal) =>
      let method := if original == normal then "BUILD.REFLEXIVITY"
        else "CLAUSE.STANDARDIZE-NEGATIVE-TERM-BLDR"
      let (index, next) := appendNode built (.unsupported method) (.pequal original normal) []
      (index :: proofs, next)
  return appendNode nodes (.unsupported "CLAUSE.UPDATE-CLAUSE-BLDR") claim
    (reordered :: equalities.reverse)

/-- The extra clause belongs only to the corresponding Level 6 source node.
All other typed extras remain available to their predecessor recognizers. -/
structure Extra where
  prior : Level3.Extra
  clause : Option (List Term) := none

structure Proof where
  dag : Level2.Dag
  extras : Array Extra

private structure Lowered where
  indices : Array Nat := #[]
  nodes : Nodes := #[]
  extras : Array Level3.Extra := #[]

private def lowerStep (arity : String → Nat → Bool) (built : Lowered)
    (entry : DagNode × Extra) : Option Lowered := do
  let (node, payload) := entry
  let ⟨indices, prior, payloads⟩ := built
  let premises ← node.premises.mapM fun index => indices[index]?
  let tag := match node.method with
    | .unsupported name => name
    | _ => ""
  if dispatcher.contains tag then
    if tag != simpleSplit || node.extras.isSome then none else
      let .none := payload.prior | none
      let clause ← payload.clause
      let oldSize := prior.size
      let (index, nodes) ← lowerSplit arity clause node.conclusion premises prior
      if (nodes[index]?).map DagNode.conclusion != some node.conclusion then none else
        some ⟨indices.push index, nodes, payloads ++ Array.replicate (nodes.size - oldSize) .none⟩
  else if payload.clause.isSome then none
  else
    let (index, nodes) := appendNode prior node.method node.conclusion premises node.extras
    some ⟨indices.push index, nodes, payloads.push payload.prior⟩

def lower (ctx : Context) (proof : Proof) : Option Level3.Proof := do
  if proof.dag.nodes.size != proof.extras.size then none else
    let table := Level2.indexArities ctx.arities
    let built ← (proof.dag.nodes.toList.zip proof.extras.toList).foldlM
      (lowerStep (Level2.indexedArity table)) {}
    let roots ← proof.dag.roots.mapM fun index => built.indices[index]?
    return ⟨⟨built.nodes, roots⟩, built.extras⟩

/-- Replay each generated step through the predecessor graph checker and
compare the exact ordered root claims. -/
@[expose] def check (ctx : Context) (proof : Proof) : Option (List Formula) := do
  let claims ← proof.dag.claims
  let checked ← Level5.check ctx (← lower ctx proof)
  if checked = claims then some checked else none

end Silmaril.Milawa.Level6
