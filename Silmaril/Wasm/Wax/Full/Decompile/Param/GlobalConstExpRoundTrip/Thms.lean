module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstExp.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstExpLower.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.PipelineBytes.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamGlobalConstExpRoundTrip

/-! # End-to-end round trips of the constant-global module with an optional global export

`gConstI32Exp b exp` is the immutable `i32` constant-global module `gConstI32 b`. When
`exp = some n`, the global is also exported as `n`, and that export precedes `"run"`. For
`exp = none` it is `gConstI32 b` itself.

**Representation round trip.** `gConstI32Exp_pipeline`: production
`RoundTrip.pipeline (gConstI32Exp b exp) = .ok (gConstI32Exp b exp)`. That is decompile,
render, parse, then `RoundTrip.compileCore` (lower, resolve, Core projection). It is not a
statement about `Pipeline.compile`. The caller supplies no fuel hypothesis: the proof unfolds
the dispatcher's internal cap. The `none` case is the merged `gConstI32_pipeline`.

**Every accepted encoding.** `bytesClosed_gConstI32Exp` is `RoundTrip.bytesClosed_of_pipeline`
on the fixed point. `gConstI32Exp_bytesClosed_encoded` adds encoder success: the encoder
returns some `bs`, and every decoder-accepted encoding goes through the production stages back
to the module. It re-encodes to exactly `.ok bs` and has `canonical? = some bs`.

**Premises.**
* `exp ≠ some "run"` is genuine: export names must be distinct. Validation inside production
  decompile and the module check inside production lowering both reject the duplicate. The
  pipeline and `BytesClosed` theorems need nothing else.
* Encoder success takes `L + 14 < 2 ^ 32` for the name's UTF-8 size `L`. This is a
  **sufficient** condition, not an exact one. The encoder writes `L` and the export section's
  byte length `L + |encU L| + 9` as `u32`s, so the exact requirement is `L < 2 ^ 32` and
  `L + |encU L| + 9 < 2 ^ 32`. The stated bound implies both through `encU_length_le_five`
  (`|encU L| ≤ 5`). Necessity of the stated bound is not proved.

**Domain.** Only the export order `[n ↦ global 0, "run" ↦ func 0]` is covered. Production
decompile rejects the order `["run" ↦ func 0, n ↦ global 0]`. -/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.RoundTrip

/-- With no export the module is `gConstI32 b`. -/
theorem gConstI32Exp_none (b : BitVec 32) : gConstI32Exp b none = gConstI32 b := rfl

/-- **Representation round trip**: the production pipeline is the identity on the family. -/
theorem gConstI32Exp_pipeline (b : BitVec 32) (exp : Option String) (hexp : exp ≠ some "run") :
    RoundTrip.pipeline (gConstI32Exp b exp) = .ok (gConstI32Exp b exp) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstExpRoundTrip.pipeline b exp hexp

/-- **Encoder success** under the sufficient bound `L + 14 < 2 ^ 32` on the export name's UTF-8
size `L` (it implies the exact `u32` requirements via `encU_length_le_five`). -/
theorem gConstI32Exp_encode_ok (b : BitVec 32) (exp : Option String)
    (hsz : ∀ n, exp = some n → n.utf8ByteSize + 14 < 2 ^ 32) :
    ∃ bs, Silmaril.Wasm.Binaryen.Exe.encodeModule? (gConstI32Exp b exp) = .ok bs :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstExpRoundTrip.encodeModule_ok b exp hsz

/-- Every decoder-accepted encoding of the module closes. -/
theorem bytesClosed_gConstI32Exp (b : BitVec 32) (exp : Option String)
    (hexp : exp ≠ some "run") : BytesClosed (gConstI32Exp b exp) :=
  bytesClosed_of_pipeline (gConstI32Exp_pipeline b exp hexp)

/-- **Positive byte closure**: the production encoder succeeds with some `bs`, and every
decoder-accepted encoding compiles back and re-encodes to exactly `.ok bs`, its canonical form
`some bs`. -/
theorem gConstI32Exp_bytesClosed_encoded (b : BitVec 32) (exp : Option String)
    (hexp : exp ≠ some "run") (hsz : ∀ n, exp = some n → n.utf8ByteSize + 14 < 2 ^ 32) :
    ∃ bs, Silmaril.Wasm.Binaryen.Exe.encodeModule? (gConstI32Exp b exp) = .ok bs ∧
      ∀ bytes : ByteArray,
        Silmaril.Wasm.Binary.Core.Decode.decodeModule bytes = .ok (gConstI32Exp b exp) →
        ∃ d s p, Convert.decompileBytes bytes = .ok d ∧ Render.render d = .ok s ∧
          parseString s = .ok p ∧ compileCore p = .ok (gConstI32Exp b exp) ∧
          (compileCore p >>= Silmaril.Wasm.Binaryen.Exe.encodeModule?) = .ok bs ∧
          Silmaril.Wasm.Binary.Core.canonical? bytes = some bs :=
  let ⟨bs, he⟩ := gConstI32Exp_encode_ok b exp hsz
  ⟨bs, he, fun _ hb => bytesClosed_encoded (bytesClosed_gConstI32Exp b exp hexp) hb he⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param
