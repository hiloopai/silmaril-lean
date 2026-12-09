module

public import Silmaril.Wasm.Wax.Full.Decompile.PipelineBytes.Defs
public import Silmaril.Wasm.Binary.Core.Canonical.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.PipelineBytes

@[expose] public section

/-! # From the Core round trip to every accepted byte encoding

The decompile families each prove a Core-level fixed point `RoundTrip.pipeline m = .ok m` and,
separately and family by family, byte entry, encoder fixpoints and canonicalization. This file
composes the first with the certified decoder once, for **every** Core module:

* `bytesClosed_of_pipeline`: a Core fixed point is closed under all decoder-accepted encodings
  (`BytesClosed`): decompile, render, parse and `compileCore` return `m`, and re-encoding agrees
  with `encodeModule? m` and with `Binary.Core.canonical? b`. This is agreement only: when the
  encoder fails on `m`, both are failures (`canonical? b = none`);
* `bytesClosed_encoded`: with encoder success `encodeModule? m = .ok bs`, every accepted
  encoding `b` re-encodes to exactly `.ok bs`, and `canonical? b = some bs`;
* `pipeline_of_bytesClosed`, `pipeline_iff_bytes`: conversely, one accepted encoding that goes
  through the production stages back to `m` gives the Core fixed point. The Core and the
  certified-byte entry points are therefore equivalent;
* `bytesFixpoint`: with production encoder success (`encodeModule? m = .ok bs`) and the
  decoder's locals limit, the encoder's own bytes are decoded as `m`, round-trip to `m`, and
  re-encode to exactly `bs`, which is canonical.

These generic theorems have no fuel or size premises. Whatever premises a family's Core theorem
has are inherited by its instance (`Param/PipelineBytes`). Equal canonical outputs for two encodings are exactly
equal decoded modules (`Binary.Core.canonical?_eq_iff`); nothing here relates canonical bytes to
the raw input beyond that. The claims are structural, through production's own stages; there is
no semantic claim.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.RoundTrip

open Silmaril.Wasm

/-- A Core-level fixed point of the production round trip is closed under every accepted byte
encoding. -/
theorem bytesClosed_of_pipeline {m : Wasm.Module} (hpl : pipeline m = .ok m) : BytesClosed m :=
  Proofs.Wasm.Wax.Full.Decompile.PipelineBytes.bytesClosed_of_pipeline hpl

/-- One accepted encoding of `m` that closes gives the Core-level fixed point. -/
theorem pipeline_of_bytesClosed {m : Wasm.Module} {b : ByteArray} (h : BytesClosed m)
    (hb : Binary.Core.Decode.decodeModule b = .ok m) : pipeline m = .ok m :=
  Proofs.Wasm.Wax.Full.Decompile.PipelineBytes.pipeline_of_bytesClosed h hb

/-- **Core and certified bytes agree.** For any accepted encoding `b` of `m`, the Core round trip
returns `m'` exactly when the production stages from `b` compile back to `m'`. -/
theorem pipeline_iff_bytes {m m' : Wasm.Module} {b : ByteArray}
    (hb : Binary.Core.Decode.decodeModule b = .ok m) :
    pipeline m = .ok m' ↔ ∃ d s p, Convert.decompileBytes b = .ok d ∧ Render.render d = .ok s ∧
      Full.parseString s = .ok p ∧ compileCore p = .ok m' :=
  ⟨fun h => Proofs.Wasm.Wax.Full.Decompile.PipelineBytes.bytes_of_pipeline h hb,
    Proofs.Wasm.Wax.Full.Decompile.PipelineBytes.pipeline_of_bytes hb⟩

/-- **Accepted input with encoder success**: every accepted encoding of a closed module re-encodes
to exactly the encoder's bytes `bs`, which are its canonical form. -/
theorem bytesClosed_encoded {m : Wasm.Module} {b : ByteArray} {bs : List UInt8}
    (h : BytesClosed m) (hb : Binary.Core.Decode.decodeModule b = .ok m)
    (henc : Binaryen.Exe.encodeModule? m = .ok bs) :
    ∃ d s p, Convert.decompileBytes b = .ok d ∧ Render.render d = .ok s ∧
      Full.parseString s = .ok p ∧ compileCore p = .ok m ∧
      (compileCore p >>= Binaryen.Exe.encodeModule?) = .ok bs ∧
      Binary.Core.canonical? b = some bs :=
  Proofs.Wasm.Wax.Full.Decompile.PipelineBytes.bytesClosed_encoded h hb henc

/-- **Encoder-produced bytes** of a closed module are decoded as it, round-trip to it, and
re-encode to themselves, which are canonical. -/
theorem bytesFixpoint {m : Wasm.Module} {bs : List UInt8} (h : BytesClosed m)
    (henc : Binaryen.Exe.encodeModule? m = .ok bs) (hmax : Binary.Core.WithinLocalsLimit m) :
    Binary.Core.Decode.decodeModule ⟨bs.toArray⟩ = .ok m ∧
      ∃ d s p, Convert.decompileBytes ⟨bs.toArray⟩ = .ok d ∧ Render.render d = .ok s ∧
        Full.parseString s = .ok p ∧ compileCore p = .ok m ∧
        (compileCore p >>= Binaryen.Exe.encodeModule?) = .ok bs ∧
        Binary.Core.canonical? ⟨bs.toArray⟩ = some bs :=
  Proofs.Wasm.Wax.Full.Decompile.PipelineBytes.bytesFixpoint h henc hmax

end Silmaril.Wasm.Wax.Full.Decompile.RoundTrip
