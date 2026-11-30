module

public import Silmaril.Logic.Milawa.Level4.Defs
public import Silmaril.Logic.Milawa.Level5.Generated.Defs
public import Silmaril.Logic.Milawa.Level5.Lambda.Defs
public import Silmaril.Logic.Milawa.Level5.ClauseUpdate.Defs
public import Silmaril.Logic.Milawa.Level5.EqualityTrace.Defs

public section

namespace Silmaril.Milawa.Level5

open Level2 (DagNode)
open Level3 (Nodes appendNode)

private def schemas : Std.HashMap String Level3.Schema :=
  Std.HashMap.ofList (generatedSchemas.map fun rule => (rule.name, rule))

def inDispatcher (name : String) : Bool := (dispatcher.lookup name).isSome

def hasMethod (name : String) : Bool :=
  inDispatcher name && ((Lambda.variant name).isSome || (ClauseUpdate.variant name).isSome ||
    (Eqtrace.variant name).isSome || schemas.contains name)

private structure Lowered where
  indices : Array Nat := #[]
  nodes : Nodes := #[]
  extras : Array Level3.Extra := #[]

private def lowerStep (arity : String → Nat → Bool) (built : Lowered)
    (entry : DagNode × Level3.Extra) : Option Lowered := do
  let (node, payload) := entry
  let ⟨indices, prior, payloads⟩ := built
  let premises ← node.premises.mapM fun index => indices[index]?
  let tag := match node.method with
    | .unsupported name => name
    | _ => ""
  if inDispatcher tag then
    if node.extras.isSome then none else
      let oldSize := prior.size
      let (index, nodes) ← match Lambda.variant tag, payload with
        | some disjoined, .lambdaArgs formals body =>
          Lambda.lower arity disjoined formals body node.conclusion premises prior
        | none, .none =>
          match ClauseUpdate.variant tag with
          | some kind => ClauseUpdate.lower kind node.conclusion premises prior
          | none => do
            let schema ← schemas[tag]?
            Level3.Schema.lower schemas arity (generatedSchemas.length + 1) schema node.conclusion
              premises none prior
        | none, .equalityTrace trace box => do
          let contradiction ← Eqtrace.variant tag
          Eqtrace.lower arity contradiction trace box node.conclusion premises prior
        | _, _ => none
      if (nodes[index]?).map DagNode.conclusion != some node.conclusion then none else
        some ⟨indices.push index, nodes, payloads ++ Array.replicate (nodes.size - oldSize) .none⟩
  else
    let (index, nodes) := appendNode prior node.method node.conclusion premises node.extras
    some ⟨indices.push index, nodes, payloads.push payload⟩

def lower (ctx : Context) (input : Level3.Proof) : Option Level3.Proof := do
  if input.dag.nodes.size != input.extras.size then none else
    let table := Level2.indexArities ctx.arities
    let built ← (input.dag.nodes.toList.zip input.extras.toList).foldlM
      (lowerStep (Level2.indexedArity table)) {}
    let roots ← input.dag.roots.mapM fun i => built.indices[i]?
    pure ⟨⟨built.nodes, roots⟩, built.extras⟩

@[expose] def check (ctx : Context) (input : Level3.Proof) : Option (List Formula) := do
  let claims ← input.dag.claims
  let results ← Level4.check ctx (← lower ctx input)
  if claims = results then some results else none

end Silmaril.Milawa.Level5
