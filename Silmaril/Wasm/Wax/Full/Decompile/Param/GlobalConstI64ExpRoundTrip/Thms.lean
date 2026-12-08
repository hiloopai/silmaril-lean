module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstI64Exp.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstI64ExpLower.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.PipelineBytes.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamGlobalConstI64ExpRoundTrip

/-! # End-to-end round trips of the `i64` constant-global module with an optional global export

`gConstI64Exp b exp` is the immutable `i64` constant-global module `gConstI64 b`. When
`exp = some n`, the global is also exported as `n`, and that export precedes `"run"`. For
`exp = none` it is `gConstI64 b` itself. The `i64` companion of `GlobalConstExpRoundTrip`
(#9889), for every `b : BitVec 64` (both signs, `-2 ^ 63` and `2 ^ 63 - 1` included).

**Representation round trip.** `gConstI64Exp_pipeline`: production
`RoundTrip.pipeline (gConstI64Exp b exp) = .ok (gConstI64Exp b exp)`. That is decompile,
render, parse, then `RoundTrip.compileCore` (lower, resolve, Core projection). It is not a
statement about `Pipeline.compile`. The caller supplies no fuel hypothesis: the proof unfolds
the dispatchers' internal caps. The `none` case is the merged `gConstI64_pipeline` (#9825).

**Every accepted encoding.** `bytesClosed_gConstI64Exp` is `RoundTrip.bytesClosed_of_pipeline`
on the fixed point. `gConstI64Exp_bytesClosed_encoded` adds encoder success: the encoder
returns some `bs`, and every decoder-accepted encoding goes through the production stages back
to the module. It re-encodes to exactly `.ok bs` and has `canonical? = some bs`.

**Premises.**
* `exp ≠ some "run"` is genuine: export names must be distinct. Validation inside production
  decompile and the module check inside production lowering both reject the duplicate. The
  pipeline and `BytesClosed` theorems need nothing else.
* Encoder success takes, for `exp = some n` with UTF-8 size `L`, `L < 2 ^ 32` and
  `L + |encU L| + 9 < 2 ^ 32`. This is the **exact** condition: `gConstI64Exp_encode_ok_iff`
  proves it necessary and sufficient. The encoder writes `L` and the export section's byte
  length `L + |encU L| + 9` as `u32`s; every other section is fixed. For `exp = none` there is
  no premise.

**Domain.** Only the export order `[n ↦ global 0, "run" ↦ func 0]` is covered. Production
decompile rejects the order `["run" ↦ func 0, n ↦ global 0]`. -/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.RoundTrip

/-- With no export the module is `gConstI64 b`. -/
theorem gConstI64Exp_none (b : BitVec 64) : gConstI64Exp b none = gConstI64 b := rfl

/-- **Representation round trip**: the production pipeline is the identity on the family. -/
theorem gConstI64Exp_pipeline (b : BitVec 64) (exp : Option String) (hexp : exp ≠ some "run") :
    RoundTrip.pipeline (gConstI64Exp b exp) = .ok (gConstI64Exp b exp) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstI64ExpRoundTrip.pipeline b exp hexp

/-- **Encoder success, exact condition**: the production encoder succeeds iff the export name's
UTF-8 size `L` (if any) and the export section's byte length `L + |encU L| + 9` fit in `u32`. -/
theorem gConstI64Exp_encode_ok_iff (b : BitVec 64) (exp : Option String) :
    (∃ bs, Silmaril.Wasm.Binaryen.Exe.encodeModule? (gConstI64Exp b exp) = .ok bs) ↔
      ∀ n, exp = some n → n.utf8ByteSize < 2 ^ 32 ∧
        n.utf8ByteSize + (Silmaril.Wasm.Binaryen.Exe.encU n.utf8ByteSize).length + 9 < 2 ^ 32 :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstI64ExpRoundTrip.encodeModule_ok_iff b exp

/-- Every decoder-accepted encoding of the module closes. -/
theorem bytesClosed_gConstI64Exp (b : BitVec 64) (exp : Option String)
    (hexp : exp ≠ some "run") : BytesClosed (gConstI64Exp b exp) :=
  bytesClosed_of_pipeline (gConstI64Exp_pipeline b exp hexp)

/-- **Positive byte closure**: under the exact `u32` condition on the export name, the
production encoder succeeds with some `bs`, and every decoder-accepted encoding compiles back
and re-encodes to exactly `.ok bs`, its canonical form `some bs`. -/
theorem gConstI64Exp_bytesClosed_encoded (b : BitVec 64) (exp : Option String)
    (hexp : exp ≠ some "run")
    (hsz : ∀ n, exp = some n → n.utf8ByteSize < 2 ^ 32 ∧
      n.utf8ByteSize + (Silmaril.Wasm.Binaryen.Exe.encU n.utf8ByteSize).length + 9 < 2 ^ 32) :
    ∃ bs, Silmaril.Wasm.Binaryen.Exe.encodeModule? (gConstI64Exp b exp) = .ok bs ∧
      ∀ bytes : ByteArray,
        Silmaril.Wasm.Binary.Core.Decode.decodeModule bytes = .ok (gConstI64Exp b exp) →
        ∃ d s p, Convert.decompileBytes bytes = .ok d ∧ Render.render d = .ok s ∧
          parseString s = .ok p ∧ compileCore p = .ok (gConstI64Exp b exp) ∧
          (compileCore p >>= Silmaril.Wasm.Binaryen.Exe.encodeModule?) = .ok bs ∧
          Silmaril.Wasm.Binary.Core.canonical? bytes = some bs :=
  let ⟨bs, he⟩ := (gConstI64Exp_encode_ok_iff b exp).mpr hsz
  ⟨bs, he, fun _ hb => bytesClosed_encoded (bytesClosed_gConstI64Exp b exp hexp) hb he⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param
