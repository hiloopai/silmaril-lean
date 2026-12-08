module

public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs
public import Silmaril.Wasm.Binary.Core.Canonical.Defs

@[expose] public section

/-! # Byte closure of a Core module under the production round trip

`BytesClosed m` says that the production decompile round trip handles **every** byte string the
certified decoder reads as `m`, not just one fixture encoding:

* production `Convert.decompileBytes b` returns an AST `d`;
* production `Render.render d` and `parseString` return a source module `p`;
* production `RoundTrip.compileCore p` returns exactly `m`;
* re-encoding the compiled module is the production encoder on `m`, and the existing byte normal
  form `Binary.Core.canonical? b` is that encoder output.

**The encoder may fail.** These last two equations relate results; they do not assert success.
If `encodeModule? m` is an error (for example a size field past the `u32` range), then
re-encoding is that same error and `canonical? b = none`. Positive bytes need encoder-success
evidence: see `RoundTrip.bytesClosed_encoded` and `RoundTrip.bytesFixpoint`.

Different accepted encodings of `m` (padded LEB128s, custom sections, …) all compile back to the
same `m` and the same canonical bytes. Raw equality with `b` is not claimed. The predicate is a
property of the module only; `PipelineBytes/Thms.lean` derives it from the Core-level equation
`RoundTrip.pipeline m = .ok m`.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.RoundTrip

open Silmaril.Wasm

/-- Every decoder-accepted encoding of `m` goes through production decompile, render, parse and
compile back to `m`; re-encoding agrees with the encoder on `m` and with `canonical? b`, both of
which are `none`/an error when the encoder fails on `m`. -/
def BytesClosed (m : Wasm.Module) : Prop :=
  ∀ b : ByteArray, Binary.Core.Decode.decodeModule b = .ok m →
    ∃ d s p, Convert.decompileBytes b = .ok d ∧ Render.render d = .ok s ∧
      Full.parseString s = .ok p ∧ compileCore p = .ok m ∧
      (compileCore p >>= Binaryen.Exe.encodeModule?) = Binaryen.Exe.encodeModule? m ∧
      Binary.Core.canonical? b = (Binaryen.Exe.encodeModule? m).toOption

end Silmaril.Wasm.Wax.Full.Decompile.RoundTrip
