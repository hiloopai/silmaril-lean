module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstExpNormalize.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstExpRoundTrip.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstI64ExpRoundTrip.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.ExportNormalize.Thms

@[expose] public section

/-! # Normalized round trips of the constant-global modules with the function export first

`gConstI32ExpRev b n` and `gConstI64ExpRev b n` export `["run" ↦ func 0, n ↦ global 0]`. For
every `b` and every name `n`:
* **production rejects them**: they are not in field order, so `Convert.decompile`, and hence
  `RoundTrip.pipeline`, fails on them (`pipeline_gConstI32ExpRev_ne_ok`);
* **explicit normalization** reorders their exports to the field-order module
  `gConstI32Exp b (some n)` (`withFieldOrderExports_gConstI32ExpRev`), which differs from them in
  the export section only, by a swap.

For `n ≠ "run"` (export names must be distinct), the **normalized round trip** holds
(`normalizedRoundTrip_gConstI32ExpRev`). Its success comes from the landed family fixed point
`gConstI32Exp_pipeline` (respectively `gConstI64Exp_pipeline`) through
`ExportNormalize.normalizedRoundTrip_of_eq`, not from an assumed pipeline success; the spec
corollaries add the permutation, non-export-field and `BytesClosed` facts. The pipeline is
`RoundTrip.pipeline` (decompile, render, parse, `RoundTrip.compileCore`), not
`Pipeline.compile`; there is no fuel premise. For positive bytes under encoder success, apply
`gConstI32Exp_bytesClosed_encoded` / `gConstI64Exp_bytesClosed_encoded` to the normalized module.

This is normalization, not equivalence: the output's export order is `[n, "run"]`, observably
different from the input's `["run", n]`. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm
open Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.ExportOrder
open Silmaril.Wasm.Wax.Full.Decompile.ExportNormalize
open Silmaril.Wasm.Wax.Full.Decompile.RoundTrip

/-! ## `i32` -/

theorem withFieldOrderExports_gConstI32ExpRev (b : BitVec 32) (n : String) :
    withFieldOrderExports (gConstI32ExpRev b n) = gConstI32Exp b (some n) := rfl

theorem gConstI32ExpRev_not_inFieldOrder (b : BitVec 32) (n : String) :
    ¬ExportsInFieldOrder (gConstI32ExpRev b n) := by
  rw [← withFieldOrderExports_eq_self_iff, withFieldOrderExports_gConstI32ExpRev]
  intro h
  simpa [gConstI32Exp, gConstI32ExpRev] using congrArg Wasm.Module.exports h

/-- Production rejects the function-first order. -/
theorem pipeline_gConstI32ExpRev_ne_ok (b : BitVec 32) (n : String) (w : Wasm.Module) :
    pipeline (gConstI32ExpRev b n) ≠ .ok w :=
  pipeline_ne_ok_of_not_inFieldOrder (gConstI32ExpRev_not_inFieldOrder b n) w

/-- **Normalized round trip**, from the landed fixed point `gConstI32Exp_pipeline`. -/
theorem normalizedRoundTrip_gConstI32ExpRev (b : BitVec 32) (n : String) (hn : n ≠ "run") :
    NormalizedRoundTrip (gConstI32ExpRev b n) :=
  normalizedRoundTrip_of_eq (withFieldOrderExports_gConstI32ExpRev b n)
    (gConstI32Exp_pipeline b (some n) (by simpa using hn))

/-- The normalized output: the field-order module, equal to the input except for its export
section, which is the input's with its two entries swapped; closed under every accepted
encoding. -/
theorem gConstI32ExpRev_normalized_spec (b : BitVec 32) (n : String) (hn : n ≠ "run") :
    pipeline (withFieldOrderExports (gConstI32ExpRev b n)) = .ok (gConstI32Exp b (some n)) ∧
      SameExceptExports (gConstI32Exp b (some n)) (gConstI32ExpRev b n) ∧
      (gConstI32Exp b (some n)).exports.Perm (gConstI32ExpRev b n).exports ∧
      BytesClosed (gConstI32Exp b (some n)) :=
  ⟨normalizedRoundTrip_gConstI32ExpRev b n hn, rfl, List.Perm.swap _ _ _,
    bytesClosed_gConstI32Exp b (some n) (by simpa using hn)⟩

/-! ## `i64` -/

theorem withFieldOrderExports_gConstI64ExpRev (b : BitVec 64) (n : String) :
    withFieldOrderExports (gConstI64ExpRev b n) = gConstI64Exp b (some n) := rfl

theorem gConstI64ExpRev_not_inFieldOrder (b : BitVec 64) (n : String) :
    ¬ExportsInFieldOrder (gConstI64ExpRev b n) := by
  rw [← withFieldOrderExports_eq_self_iff, withFieldOrderExports_gConstI64ExpRev]
  intro h
  simpa [gConstI64Exp, gConstI64ExpRev] using congrArg Wasm.Module.exports h

/-- Production rejects the function-first order. -/
theorem pipeline_gConstI64ExpRev_ne_ok (b : BitVec 64) (n : String) (w : Wasm.Module) :
    pipeline (gConstI64ExpRev b n) ≠ .ok w :=
  pipeline_ne_ok_of_not_inFieldOrder (gConstI64ExpRev_not_inFieldOrder b n) w

/-- **Normalized round trip**, from the landed fixed point `gConstI64Exp_pipeline`. -/
theorem normalizedRoundTrip_gConstI64ExpRev (b : BitVec 64) (n : String) (hn : n ≠ "run") :
    NormalizedRoundTrip (gConstI64ExpRev b n) :=
  normalizedRoundTrip_of_eq (withFieldOrderExports_gConstI64ExpRev b n)
    (gConstI64Exp_pipeline b (some n) (by simpa using hn))

theorem gConstI64ExpRev_normalized_spec (b : BitVec 64) (n : String) (hn : n ≠ "run") :
    pipeline (withFieldOrderExports (gConstI64ExpRev b n)) = .ok (gConstI64Exp b (some n)) ∧
      SameExceptExports (gConstI64Exp b (some n)) (gConstI64ExpRev b n) ∧
      (gConstI64Exp b (some n)).exports.Perm (gConstI64ExpRev b n).exports ∧
      BytesClosed (gConstI64Exp b (some n)) :=
  ⟨normalizedRoundTrip_gConstI64ExpRev b n hn, rfl, List.Perm.swap _ _ _,
    bytesClosed_gConstI64Exp b (some n) (by simpa using hn)⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param
