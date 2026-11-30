module

public import Silmaril.Logic.Milawa.Level6.Defs

public section

namespace Silmaril.Milawa.Level7

open Level2 (DagNode)
open Level3 (Nodes appendNode)
open Level5.ClauseUpdate (disjoin literal)

def split : String := "CLAUSE.SPLIT-BLDR"
def fallback : String := "LEVEL6.STEP-OKP"

structure Split where
  lift : Bool
  liftLimit : Nat
  splitLimit : Nat
  clause : List Term

private def scalar : Term → Bool
  | .var _ | .quote _ => true
  | _ => false

private def nonNilQuote : Term → Bool
  | .quote value => value != .nil
  | _ => false

/-- With no lifting and split limit zero, this scalar slice has a single
reversed frontier. An obvious quoted literal causes cleaning to drop it,
so the exact source guard requires an empty list of child conclusions. -/
private def Split.origin (arity : String → Nat → Bool) (payload : Split)
    (claim : Formula) (noChildren : Bool) : Option Term := do
  if payload.lift || payload.splitLimit != 0 || !noChildren ||
      !payload.clause.all (fun term => scalar term && term.wellFormed arity) ||
      disjoin (payload.clause.map literal) != some claim then none
  else payload.clause.find? nonNilQuote

def Split.guard (arity : String → Nat → Bool) (payload : Split)
    (claim : Formula) (children : List Formula) : Bool :=
  (payload.origin arity claim children.isEmpty).isSome

structure Proof where
  inherited : Level6.Proof
  splits : Array (Option Split)

private structure Lowered where
  indices : Array Nat := #[]
  nodes : Nodes := #[]
  extras : Array Level6.Extra := #[]

private def lowerStep (arity : String → Nat → Bool) (built : Lowered)
    (entry : DagNode × Level6.Extra × Option Split) : Option Lowered := do
  let (node, extra, payload) := entry
  let ⟨indices, nodes, extras⟩ := built
  let children ← node.premises.mapM fun i => indices[i]?
  if node.method == .unsupported split then
    if node.extras.isSome || extra.clause.isSome || extra.native.isSome then none else do
      let .none := extra.prior | none
      let payload ← payload
      let obvious ← payload.origin arity node.conclusion children.isEmpty
      let unit := literal obvious
      let (index, nodes) := appendNode nodes (.unsupported "CLAUSE.OBVIOUS-TERM-BLDR") unit []
      let extras := extras.push { prior := .none }
      if unit == node.conclusion then return ⟨indices.push index, nodes, extras⟩
      let (result, nodes) := appendNode nodes (.unsupported "BUILD.GENERIC-SUBSET") node.conclusion [index]
      return ⟨indices.push result, nodes,
        extras.push { prior := .subset [unit] (payload.clause.map literal) }⟩
  else if payload.isSome then none
  else
    let (index, nodes) := appendNode nodes node.method node.conclusion children node.extras
    some ⟨indices.push index, nodes, extras.push extra⟩

def lower (ctx : Context) (proof : Proof) : Option Level6.Proof := do
  let base := proof.inherited
  if base.dag.nodes.size != base.extras.size || base.dag.nodes.size != proof.splits.size then none
  else
    let entries := base.dag.nodes.toList.zip (base.extras.toList.zip proof.splits.toList)
    let arity := Level2.indexedArity (Level2.indexArities ctx.arities)
    let built ← entries.foldlM (lowerStep arity) {}
    let roots ← base.dag.roots.mapM fun i => built.indices[i]?
    return { dag := ⟨built.nodes, roots⟩, extras := built.extras, recipes := base.recipes }

/-- The inherited proof checker checks every emitted step in the same context. -/
@[expose] def check (ctx : Context) (proof : Proof) : Option (List Formula) := do
  let claims ← proof.inherited.dag.claims
  let checked ← Level6.check ctx (← lower ctx proof)
  if checked = claims then some checked else none

end Silmaril.Milawa.Level7
