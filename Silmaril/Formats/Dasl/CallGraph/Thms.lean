module

public import Silmaril.Formats.Dasl.CallGraph.Refinement.Defs
public import Silmaril.Formats.Dasl.Wire.Canonical.Thms
import Silmaril.Proofs.Formats.Dasl.CallGraph.Refinement

public section

namespace Silmaril.Formats.Dasl.CallGraph

theorem Graph.check_iff {g : Graph} : g.check = true ↔ g.WF := decide_eq_true_iff

theorem dasl_roundtrip {Ref Name : Type} (g : CheckedGraph) :
    fromDasl? (toDasl g : Tree Ref Name) = some g := by
  rcases g with ⟨graph, valid⟩
  simp [fromDasl?, toDasl, Encode.TotalCodec.recovers, Graph.checked?, valid]

/-- A successful bounded DASL serialization recovers the checked graph. -/
theorem wire_roundtrip {g : CheckedGraph} {bytes : ByteArray} (encoded : wireEncode? g = some bytes) :
    wireDecode? bytes = some g := by
  rw [wireDecode?, Wire.parse_renderBounded encoded]
  exact dasl_roundtrip g

@[expose] def daslCodec {Ref Name : Type} : Encode.TotalCodec CheckedGraph (Tree Ref Name) :=
  ⟨toDasl, fromDasl?, dasl_roundtrip⟩

@[expose] def wireCodec : Encode.PartialCodec CheckedGraph ByteArray :=
  ⟨wireEncode?, wireDecode?, fun _ _ => wire_roundtrip⟩

variable {Call : Type} {g wide narrow widest : Graph} {model : CallModel Call} {artifact : ByteArray}

theorem CallModel.project_mem_trace {calls : List Call} {call : Call} (member : call ∈ calls)
    (inScope : model.inScope artifact call = true) : model.project call ∈ model.projectTrace artifact calls :=
  List.mem_map.mpr ⟨call, List.mem_filter.mpr ⟨member, inScope⟩, rfl⟩

theorem CallModel.project_mem_outsideTrace {calls : List Call} {call : Call} (member : call ∈ calls)
    (outside : model.inScope artifact call = false) : model.project call ∈ model.outsideTrace artifact calls :=
  List.mem_map.mpr ⟨call, List.mem_filter.mpr ⟨member, by simp [outside]⟩, rfl⟩

theorem CallModel.projectTrace_append (left right : List Call) :
    model.projectTrace artifact (left ++ right) =
      model.projectTrace artifact left ++ model.projectTrace artifact right := by
  simp [CallModel.projectTrace, List.filter_append, List.map_append]

/-- The trace consequence ranges over every projected in-scope event of an admitted prefix. -/
theorem Refines.prefix_covered (refines : Refines g model artifact) {calls : List Call}
    (admitted : model.admits artifact calls) :
    ∀ event ∈ model.projectTrace artifact calls, g.Covers event :=
  Proofs.Formats.Dasl.CallGraph.prefix_covered refines admitted

theorem Widens.covers (widen : Widens wide narrow) {event : Event} (covered : narrow.Covers event) :
    wide.Covers event := Proofs.Formats.Dasl.CallGraph.widens_covers widen covered

theorem Widens.trans (outer : Widens widest wide) (inner : Widens wide narrow) : Widens widest narrow :=
  Proofs.Formats.Dasl.CallGraph.widens_trans outer inner

theorem Refines.widen (refines : Refines narrow model artifact) (widen : Widens wide narrow) :
    Refines wide model artifact :=
  ⟨widen.wf, widen.provenance.trans refines.provenance,
    fun admits member inScope => widen.covers (refines.covers admits member inScope)⟩

end Silmaril.Formats.Dasl.CallGraph
