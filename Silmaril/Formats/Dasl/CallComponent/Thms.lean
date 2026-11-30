module

public import Silmaril.Formats.Dasl.CallComponent.Defs
import Silmaril.Proofs.Formats.Dasl.CallComponent.Codec

public section

namespace Silmaril.Formats.Dasl.CallComponent

open Silmaril.Semantics.CallComponent

theorem decode_encode (d : Document) : codec.decode? (codec.encode d) = some d :=
  codec.recovers d

theorem readChecked_spec {expected : String} {g : Graph String String String}
    {value : Value} {d : Document} :
    readChecked expected g value = some d ↔
      codec.decode? value = some d ∧ d.graphId = expected ∧ g.Valid ∧ d.component.Valid g :=
  Proofs.Formats.Dasl.CallComponent.readChecked_spec

theorem readChecked_encode {expected : String} {g : Graph String String String} {d : Document}
    (reference : d.graphId = expected) (graph : g.Valid) (component : d.component.Valid g) :
    readChecked expected g (codec.encode d) = some d :=
  readChecked_spec.mpr ⟨decode_encode d, reference, graph, component⟩

end Silmaril.Formats.Dasl.CallComponent
