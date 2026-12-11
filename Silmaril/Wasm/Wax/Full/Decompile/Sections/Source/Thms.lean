module

public import Silmaril.Wasm.Wax.Full.Decompile.Sections.Source.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Sections.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.PipelineBytes.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.Source

@[expose] public section

/-! # Composing field contracts through production source and Core readback

`Readable` requires one independent source contract per field. The compiler premise
is separate. Lowering the located fields and resolving them must produce the plain
embedding of the input Core module. Metadata need not agree. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Sections

/-- Production decompilation, rendering and full string parsing. Only locations are erased. -/
theorem source {m : Wasm.Module} {d : Module Loc} (hf : Fields m d) (hr : Readable d) :
    ∃ s p, Render.render d = .ok s ∧ parseString s = .ok p ∧
      relocModule Loc.dummy p = d ∧ RoundTrip.sourcePrefix m = .ok p :=
  Proofs.Wasm.Wax.Full.Decompile.Sections.Source.source hf hr

/-- With a matching resolved payload, projection recovers the exact input module. -/
theorem pipeline {m : Wasm.Module} {d : Module Loc} (hf : Fields m d) (hr : Readable d)
    (hl : ∀ p, relocModule Loc.dummy p = d → ∃ t o, Lower.lowerModule p = .ok t ∧
      Resolve.module_ {} t = .ok o ∧ Bridge.toTarget m = .ok o.payload) :
    RoundTrip.pipeline m = .ok m :=
  Proofs.Wasm.Wax.Full.Decompile.Sections.Source.pipeline hf hr hl

/-- All decoder-accepted encodings close. Encoder success is separate. -/
theorem bytesClosed {m : Wasm.Module} {d : Module Loc} (hf : Fields m d) (hr : Readable d)
    (hl : ∀ p, relocModule Loc.dummy p = d → ∃ t o, Lower.lowerModule p = .ok t ∧
      Resolve.module_ {} t = .ok o ∧ Bridge.toTarget m = .ok o.payload) :
    RoundTrip.BytesClosed m :=
  RoundTrip.bytesClosed_of_pipeline (pipeline hf hr hl)

/-- An instance with no field premises. The ordered list can mix memory32 and memory64. -/
theorem memories (ms : List Wasm.MemoryType)
    (hv : ∀ mt ∈ ms, mt.Valid) :
    let m : Wasm.Module := { memories := ms }
    let d := ms.zipIdx.map (fun x => Convert.memField m x.2 x.1)
    (∀ b : ByteArray, Wasm.Binary.Core.Encodes b.data.toList m → Convert.decompileBytes b = .ok d) ∧
    ∃ s p, Render.render d = .ok s ∧ parseString s = .ok p ∧
      relocModule Loc.dummy p = d ∧ RoundTrip.sourcePrefix m = .ok p :=
  Proofs.Wasm.Wax.Full.Decompile.Sections.Source.memories ms hv

end Silmaril.Wasm.Wax.Full.Decompile.Sections
