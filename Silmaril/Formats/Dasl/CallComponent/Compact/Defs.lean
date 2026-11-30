module

public import Silmaril.Formats.Dasl.CallComponent.Defs
public import Silmaril.Formats.Dasl.CallGraph.Defs
public import Silmaril.Semantics.CallComponent.Compact.Defs

@[expose] public section

namespace Silmaril.Formats.Dasl.CallComponent

open Silmaril.Semantics.CallComponent

def projectKind : CallGraph.Kind → String
  | .call => "call"
  | .tail => "tail"
  | .import => "import"
  | .unknown => "unknown"

/-- The semantic graph uses only IDs, site kinds and target policies. The caller
keeps the full document for the provenance, labels and graph identifier. -/
def projectGraph (g : CallGraph.CheckedGraph) : Graph String String String :=
  ⟨g.val.nodeIds, g.val.sites.map fun site =>
    ⟨⟨site.caller, site.id, projectKind site.kind⟩, site.targets, site.mode == .open⟩⟩

structure IngressDocument where
  graphId : String
  componentId : String
  rows : List OpenIngress
  deriving Repr

def ingressRow : Encode.TotalCodec OpenIngress Value where
  encode port := Encode.list.encode [.string port.name, .string port.fromSite.1,
    .string port.fromSite.2]
  decode? value := do
    let [.string name, .string caller, .string site] ← Encode.list.decode? value | none
    return ⟨name, (caller, site)⟩
  recovers := by
    rintro ⟨name, ⟨caller, site⟩⟩
    rfl

/-- A detached, site-indexed ingress table for the original v1 component value. -/
def ingressCodec : Encode.TotalCodec IngressDocument Value where
  encode d := Encode.list.encode [.string "silmaril/call-component/open-ingress/v1",
    Encode.list.encode [.string d.graphId, .string d.componentId,
      (Encode.listOf ingressRow).encode d.rows]]
  decode? value := do
    let [.string "silmaril/call-component/open-ingress/v1", body] ←
      Encode.list.decode? value | none
    let [.string graph, .string component, rows] ← Encode.list.decode? body | none
    return ⟨graph, component, ← (Encode.listOf ingressRow).decode? rows⟩
  recovers d := by
    cases d
    simp [Encode.TotalCodec.recovers]

def readCompact (expectedGraphId : String) (g : Graph String String String)
    (value ingress : Value) : Option (Document × IngressDocument) := do
  let d ← codec.decode? value
  let i ← ingressCodec.decode? ingress
  if d.graphId == expectedGraphId && i.graphId == d.graphId &&
      i.componentId == d.componentId && (CompactCut.mk d.component i.rows).check g then
    some (d, i)
  else none

/-- Verify wire bytes against a supplied link-free DASL value using the canonical model. -/
def wireMatches (value : Shallow Wire.Cid) (bytes : ByteArray) : Bool :=
  let model := Wire.canonicalModel value
  letI := Wire.Bounds.value model
  decide model.Encodable && (Cbor.Drisl.links (Wire.toOrdered value)).isEmpty &&
    Cbor.Drisl.canonicalMaps model && (model.encode.toByteArray == bytes)

end Silmaril.Formats.Dasl.CallComponent
