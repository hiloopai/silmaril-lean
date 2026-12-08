module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstExpNormalize.Thms

/-! # Normalized round trips at concrete constants and names

Instances of `Param.GlobalConstExpNormalize` at `b = 7` with the export name `"g"` (`i32`) and
`b = -1` with the non-ASCII name `"g\"é"` (`i64`), plus positive bytes for the normalized `i32`
module from the landed `gConstI32Exp_bytesClosed_encoded`. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.GlobalConstExpNormalizeTests

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.ExportOrder Silmaril.Wasm.Wax.Full.Decompile.ExportNormalize
open Silmaril.Wasm.Wax.Full.Decompile.Param Silmaril.Wasm.Wax.Full.Decompile.RoundTrip

/-- Production rejects `["run", "g"]`. -/
theorem rev_rejected (w : Wasm.Module) : pipeline (gConstI32ExpRev 7 "g") ≠ .ok w :=
  pipeline_gConstI32ExpRev_ne_ok 7 "g" w

theorem rev_normalized : NormalizedRoundTrip (gConstI32ExpRev 7 "g") :=
  normalizedRoundTrip_gConstI32ExpRev 7 "g" (by decide)

theorem rev_normalized_i64 : NormalizedRoundTrip (gConstI64ExpRev (-1) "g\"é") :=
  normalizedRoundTrip_gConstI64ExpRev (-1) "g\"é" (by decide)

/-- Positive bytes for the normalized module: the encoder succeeds, and every decoder-accepted
encoding of it goes through production decompile, render, parse and compile back to it. -/
theorem rev_normalized_bytes :
    ∃ bs, Binaryen.Exe.encodeModule? (withFieldOrderExports (gConstI32ExpRev 7 "g")) = .ok bs ∧
      ∀ bytes : ByteArray, Binary.Core.Decode.decodeModule bytes =
          .ok (withFieldOrderExports (gConstI32ExpRev 7 "g")) →
        ∃ d s p, Convert.decompileBytes bytes = .ok d ∧ Render.render d = .ok s ∧
          parseString s = .ok p ∧
          compileCore p = .ok (withFieldOrderExports (gConstI32ExpRev 7 "g")) ∧
          (compileCore p >>= Binaryen.Exe.encodeModule?) = .ok bs ∧
          Binary.Core.canonical? bytes = some bs := by
  rw [withFieldOrderExports_gConstI32ExpRev]
  exact gConstI32Exp_bytesClosed_encoded 7 (some "g") (by decide)
    (fun n h => by cases h; decide)

end Silmaril.Wasm.Wax.Full.Decompile.GlobalConstExpNormalizeTests
