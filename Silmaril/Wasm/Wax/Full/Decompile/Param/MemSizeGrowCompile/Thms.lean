module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.MemSizeGrow.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.MemSizeGrowParse.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.PipelineBytes.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamMemSizeGrowCompile

@[expose] public section

/-! # Production round trips for a memory size followed by zero or more grows

One zero-parameter function returns the address type. Each grow takes the previous
result as its delta. The referenced memories must exist and agree on width. Other
defined memories can have either width. There are no imports, exports or segments.

The module theorem needs only valid declarations and typed lookups. The positive byte
theorems additionally require the count and the two variable section sizes to fit on
the wire. They use the plain Core encoder. Resolver metadata, byte identity for other
accepted encodings and runtime behavior are outside these statements. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.MemSizeGrowCompile

open Silmaril.Wasm.Wax.Full MemSizeGrow

variable (ms : List Wasm.MemoryType) (a : Wasm.AddrType) (e : Chain)

/-- Lower and resolve the actual located module, deriving both index environments.
Only its shape is specified by erasing locations. Projection recovers the Core module. -/
theorem located (hv : ∀ mt ∈ ms, mt.Valid) (ht : e.Typed ms a) (p : Module Loc)
    (hp : relocModule Loc.dummy p = ast ms a e) :
    ∃ t o, Lower.lowerModule p = .ok t ∧ Resolve.module_ {} t = .ok o ∧
      o.payload = payload ms a (resolved e) ∧ RoundTrip.compileCore p = .ok (core ms a e) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MemSizeGrowCompile.located ms a e hv ht p hp

/-- Production validation, decompilation, rendering, parsing and Core compilation. -/
theorem pipeline (hv : ∀ mt ∈ ms, mt.Valid) (ht : e.Typed ms a) :
    RoundTrip.pipeline (core ms a e) = .ok (core ms a e) := by
  obtain ⟨p, hp, _, _, hloc, _⟩ := MemSizeGrowParse.source_prefix ms a e hv ht
  obtain ⟨_, _, _, _, _, hc⟩ := located ms a e hv ht p hloc
  rw [RoundTrip.pipeline, hp]; exact hc

/-- Closure for any decoder-accepted encoding, without assuming encoder success. -/
theorem bytesClosed (hv : ∀ mt ∈ ms, mt.Valid) (ht : e.Typed ms a) :
    RoundTrip.BytesClosed (core ms a e) :=
  RoundTrip.bytesClosed_of_pipeline (pipeline ms a e hv ht)

/-- Any accepted input compiles back through the exact generated source. The
re-encoded bytes are its canonical form, even if the input contained custom sections. -/
theorem normalized (hv : ∀ mt ∈ ms, mt.Valid) (ht : e.Typed ms a) (bound : Fits ms e)
    (b : ByteArray) (hb : Wasm.Binary.Core.Decode.decodeModule b = .ok (core ms a e)) :
    ∃ p, Convert.decompileBytes b = .ok (ast ms a e) ∧
      Render.render (ast ms a e) = .ok (source ms a e) ∧
      parseString (source ms a e) = .ok p ∧ RoundTrip.compileCore p = .ok (core ms a e) ∧
      (RoundTrip.compileCore p >>= Wasm.Binaryen.Exe.encodeModule?) = .ok (fileBytes ms a e) ∧
      Wasm.Binary.Core.canonical? b = some (fileBytes ms a e) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MemSizeGrowCompile.normalized ms a e hv ht bound b hb

/-- At the plain writer output the byte path is an exact fixed point. -/
theorem writer (hv : ∀ mt ∈ ms, mt.Valid) (ht : e.Typed ms a) (bound : Fits ms e) :
    let bs := fileBytes ms a e
    Wasm.Binaryen.Exe.encodeModule? (core ms a e) = .ok bs ∧
    Wasm.Binary.Core.Decode.decodeModule ⟨bs.toArray⟩ = .ok (core ms a e) ∧
    ∃ p, Convert.decompileBytes ⟨bs.toArray⟩ = .ok (ast ms a e) ∧
      Render.render (ast ms a e) = .ok (source ms a e) ∧
      parseString (source ms a e) = .ok p ∧ RoundTrip.compileCore p = .ok (core ms a e) ∧
      (RoundTrip.compileCore p >>= Wasm.Binaryen.Exe.encodeModule?) = .ok bs := by
  obtain ⟨hw, _, _, hd, _⟩ := bytes_output ms a e hv ht bound
  obtain ⟨p, h1, h2, h3, h4, h5, _⟩ := normalized ms a e hv ht bound _ hd
  exact ⟨hw, hd, p, h1, h2, h3, h4, h5⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param.MemSizeGrowCompile
