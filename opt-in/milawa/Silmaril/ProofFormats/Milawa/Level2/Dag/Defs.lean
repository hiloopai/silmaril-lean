module

public import Silmaril.Logic.Milawa.Level2.Dag.Defs
public import Silmaril.ProofFormats.Milawa.Level2.Defs

public section

namespace Silmaril.Milawa.Wire

open Level2

private def ProofObjectGraph.node (graph : ProofObjectGraph) (index : Nat) :
    Except String ProofObjectNode :=
  match graph.nodes[index]? with
  | some node => pure node
  | none => throw "invalid object graph index"

private def ProofObjectGraph.list (graph : ProofObjectGraph) : Nat → Nat → Except String (List Nat)
  | 0, _ => throw "object graph depth exceeded"
  | fuel + 1, index => do
    let node ← graph.node index
    match node.value, node.children with
    | .symbol "NIL", _ => pure []
    | _, some (head, tail) => return head :: (← graph.list fuel tail)
    | _, none => throw "improper proof object list"

private structure LoweredDag (Payload : Type) where
  nodes : Array DagNode := #[]
  payloads : Array Payload := #[]
  resolved : Std.HashMap Nat Nat := {}

private def lower {Payload : Type}
    (decodeHead : String → Object → Except String (Method × Option Substitution × Payload))
    (graph : ProofObjectGraph) :
    Nat → Nat → LoweredDag Payload → Except String (Nat × LoweredDag Payload)
  | 0, _, _ => throw "proof graph depth exceeded"
  | fuel + 1, index, built => do
    if let some previous := built.resolved[index]? then
      return (previous, built)
    let fields ← graph.list (graph.nodes.size + 1) index
    let tag :: claim :: options := fields | throw "invalid appeal"
    let .symbol tag := (← graph.node tag).value | throw "invalid appeal method"
    let conclusion ← decodeFormula (← graph.node claim).value
    let (children, rawExtras) ← match options with
      | [] => pure ([], Object.nil)
      | [proofs] => pure (← graph.list (graph.nodes.size + 1) proofs, Object.nil)
      | [proofs, extras] =>
        pure (← graph.list (graph.nodes.size + 1) proofs, (← graph.node extras).value)
      | _ => throw "invalid appeal subproof and extras fields"
    let (method, extras, payload) ← decodeHead tag rawExtras
    let (inputs, after) ← children.foldlM (init := ([], built)) fun (inputs, current) child => do
      let (resolved, next) ← lower decodeHead graph fuel child current
      pure (resolved :: inputs, next)
    let id := after.nodes.size
    return (id, ⟨after.nodes.push ⟨method, conclusion, inputs.reverse, extras⟩,
      after.payloads.push payload, after.resolved.insert index id⟩)

/-- The original object is retained for exact standalone VERIFY conclusion
matching. Indices share only subobjects explicitly referenced by the reader. -/
def readDagWithPayload {Payload : Type}
    (decodeHead : String → Object → Except String (Method × Option Substitution × Payload))
    (text : String) (proofList : Bool) : Except String (Object × Dag × Array Payload) := do
  let graph ← readProofObjectGraph text
  let fuel := graph.nodes.size + 1
  let roots ← if proofList then graph.list fuel graph.root else pure [graph.root]
  let (ids, built) ← roots.foldlM (init := ([], {})) fun (ids, current) root => do
    let (id, next) ← lower decodeHead graph fuel root current
    pure (id :: ids, next)
  return ((← graph.node graph.root).value, ⟨built.nodes, ids.reverse⟩, built.payloads)

def readDagWith (extension : String → Except String Method)
    (text : String) (proofList : Bool) : Except String (Object × Dag) := do
  let (raw, dag, _) ← readDagWithPayload (fun tag extras => do
    let (method, sigma) ← decodeAppealHead extension tag extras
    pure (method, sigma, ())) text proofList
  pure (raw, dag)

def readLevel2Dag : String → Bool → Except String (Object × Dag) :=
  readDagWith level2Method

end Silmaril.Milawa.Wire
