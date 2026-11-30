module

public import Silmaril.Semantics.GraphFootprint.FunctionBag.Defs
public import Silmaril.Semantics.GraphFootprint.Thms
public import Silmaril.Semantics.FunctionBag.Graph.Thms
import Silmaril.Proofs.Semantics.GraphFootprint.FunctionBag

public section
namespace Silmaril.Semantics.GraphFootprint

open FunctionBag (Import Export LinkPolicy)
/-- A checked bag join and link give the same row topology as the graph
adapter. The side condition assigns each selected import to the consumer and
each selected export to the provider. -/
theorem bag_link {ABI Effect Place : Type} {Role Phase : Type*} [DecidableEq ABI] [DecidableEq Effect]
    {left right : FunctionBag.Footprint ABI Effect} {joined : FunctionBag.Footprint.Join left right}
    {bagPolicy : LinkPolicy ABI Effect Place} (linked : FunctionBag.Footprint.Linked joined bagPolicy)
    (policy : Silmaril.Semantics.Footprint.ResolutionPolicy String Role Phase
      (Binding (Import ABI Effect) (Export ABI Effect))) (phase : Phase) (consumer provider : Role)
    (roles : policy.roles phase consumer provider)
    (fromSides : ∀ b ∈ linked.witness.bindings, b.required ∈ left.shape.imports ∧
      b.offered ∈ right.shape.exports)
    (permits : ∀ b ∈ linked.witness.bindings,
      policy.permits phase consumer provider b.required.symbol (b.required, b.offered)) :
    ((left, right), linked.view) ∈ linkOn FunctionBag.Footprint.rows
      (link bagPorts (fun rows => (FunctionBag.Footprint.ofRows rows).Valid)
        policy phase consumer provider) :=
  Proofs.bag_link linked policy phase consumer provider roles fromSides permits

end Silmaril.Semantics.GraphFootprint
