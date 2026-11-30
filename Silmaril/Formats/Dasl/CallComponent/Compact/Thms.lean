module

public import Silmaril.Formats.Dasl.CallComponent.Compact.Defs
public import Silmaril.Semantics.CallComponent.Compact.Thms
import Silmaril.Proofs.Formats.Dasl.CallComponent.Compact

public section

namespace Silmaril.Formats.Dasl.CallComponent

open Silmaril.Semantics.CallComponent

/-- The adapter retains caller, site, kind and target admission for resolved IDs. -/
theorem projectGraph_admits_iff (g : CallGraph.CheckedGraph)
    (caller site : String) (kind : CallGraph.Kind) (target : String) :
    (projectGraph g).Admits ⟨⟨caller, site, projectKind kind⟩, target⟩ ↔
      ∃ row ∈ g.val.sites, row.caller = caller ∧ row.id = site ∧ row.kind = kind ∧
        (target ∈ row.targets ∨ row.mode = .open) :=
  Proofs.Formats.Dasl.CallComponent.projectGraph_admits_iff g caller site kind target

theorem readCompact_spec {expected : String} {g : Graph String String String}
    {value ingress : Value} {d : Document} {i : IngressDocument} :
    readCompact expected g value ingress = some (d, i) ↔
      codec.decode? value = some d ∧ ingressCodec.decode? ingress = some i ∧
        d.graphId = expected ∧ i.graphId = d.graphId ∧ i.componentId = d.componentId ∧
        (CompactCut.mk d.component i.rows).Valid g :=
  Proofs.Formats.Dasl.CallComponent.readCompact_spec

theorem wireMatches_sound {value : Shallow Wire.Cid} {bytes : ByteArray}
    (checked : wireMatches value bytes = true) : Wire.parse? bytes = some value :=
  Proofs.Formats.Dasl.CallComponent.wireMatches_sound checked

end Silmaril.Formats.Dasl.CallComponent
