module

public import Silmaril.Wasm.Wax.Full.Pipeline.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Bridge.Domain.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Readback.Defs

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Preservation

open Binary.Decode

/-- Sufficient conditions for the Wax reader on production bytes. In addition to
binary bounds and structural checks, `Fits.module` includes this reader's limit of
50,000 locals per body. None of these hypotheses is needed for expansion, resolution
or equality of the plain renderings. -/
structure ReaderDomain (o : Target.Output) : Prop where
  payload : Fits.module o.payload
  functions : (o.metadata.code.map (·.1)).Nodup
  ordinals : ∀ e ∈ o.metadata.code, (e.2.hints.map (·.1)).Nodup
  hints : ∀ e ∈ o.metadata.code, ∀ x ∈ e.2.hints, Fits.hints x.2
  priorities : ∀ e ∈ o.metadata.code, ∀ p, e.2.priority = some p →
    p.compilation < 2 ^ 32 ∧ ∀ q, p.optimization = some q → q < 2 ^ 32
  positive : ∀ g ∈ o.encoding.importGroups, groupSize g ≠ 0
  covered : (o.encoding.importGroups.map groupSize).sum ≤ o.payload.imports.length

end Silmaril.Wasm.Wax.Full.Preservation
