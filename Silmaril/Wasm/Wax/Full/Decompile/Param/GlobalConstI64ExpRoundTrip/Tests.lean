module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstI64ExpRoundTrip.Thms
public import Silmaril.Wasm.Wax.Full.LexInt.GConstI64Exp.Thms
public import Silmaril.Wasm.Binaryen.Exe.EncodeExportsThms

/-! # Statement checks and samples for the exported `i64` constant-global module

* The headline statements at a symbolic `b` and `exp`.
* The `none` case is `gConstI64 b`, and its fixed point is the merged one.
* The name `"g\"é"`, with a quote and a two-byte UTF-8 character: decompile, its UTF-8 size,
  the exact encoder condition, the fixed point and positive byte closure.
* The extremes `-2 ^ 63` and `2 ^ 63 - 1` (a `.largeInt` literal), exported and not. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstI64ExpRoundTripTests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.RoundTrip

/-! ## Statement checks -/

example (b : BitVec 64) (exp : Option String) (hexp : exp ≠ some "run") :
    RoundTrip.pipeline (gConstI64Exp b exp) = .ok (gConstI64Exp b exp) :=
  gConstI64Exp_pipeline b exp hexp

example (b : BitVec 64) (exp : Option String) (hexp : exp ≠ some "run") :
    BytesClosed (gConstI64Exp b exp) :=
  bytesClosed_gConstI64Exp b exp hexp

example (b : BitVec 64) (exp : Option String) :
    (∃ bs, Silmaril.Wasm.Binaryen.Exe.encodeModule? (gConstI64Exp b exp) = .ok bs) ↔
      ∀ n, exp = some n → n.utf8ByteSize < 2 ^ 32 ∧
        n.utf8ByteSize + (Silmaril.Wasm.Binaryen.Exe.encU n.utf8ByteSize).length + 9 < 2 ^ 32 :=
  gConstI64Exp_encode_ok_iff b exp

example (b : BitVec 64) (exp : Option String) (hexp : exp ≠ some "run")
    (hsz : ∀ n, exp = some n → n.utf8ByteSize < 2 ^ 32 ∧
      n.utf8ByteSize + (Silmaril.Wasm.Binaryen.Exe.encU n.utf8ByteSize).length + 9 < 2 ^ 32) :
    ∃ bs, Silmaril.Wasm.Binaryen.Exe.encodeModule? (gConstI64Exp b exp) = .ok bs ∧
      ∀ bytes : ByteArray,
        Silmaril.Wasm.Binary.Core.Decode.decodeModule bytes = .ok (gConstI64Exp b exp) →
        ∃ d s p, Convert.decompileBytes bytes = .ok d ∧ Render.render d = .ok s ∧
          parseString s = .ok p ∧ compileCore p = .ok (gConstI64Exp b exp) ∧
          (compileCore p >>= Silmaril.Wasm.Binaryen.Exe.encodeModule?) = .ok bs ∧
          Silmaril.Wasm.Binary.Core.canonical? bytes = some bs :=
  gConstI64Exp_bytesClosed_encoded b exp hexp hsz

example (b : BitVec 64) (n : String) (hn : n ≠ "run") :
    Convert.decompile (gConstI64Exp b (some n)) = .ok (gConstI64ExpAst b n) :=
  decompile_gConstI64Exp b n hn

example (b : BitVec 64) (n : String) :
    lex (gConstI64ExpText b n).toUTF8 =
      .ok (gConstI64ExpToks n (decide (b.toInt < 0)) (toString b.toInt.natAbs)) :=
  LexInt.lex_gConstI64ExpText b n

example (b : BitVec 64) (n : String) (ls : ConstLocs) (gl : GReadLocs) (el : ExpLocs)
    (hn : n ≠ "run") :
    RoundTrip.compileCore (gConstI64ExpAstAt b n ls gl el) = .ok (gConstI64Exp b (some n)) :=
  gConstI64Exp_compileCore_located b n ls gl el hn

/-! ## No export is the merged module -/

example (b : BitVec 64) : gConstI64Exp b none = gConstI64 b := rfl

example (b : BitVec 64) : RoundTrip.pipeline (gConstI64Exp b none) = .ok (gConstI64 b) :=
  gConstI64Exp_pipeline b none (by simp)

example (b : BitVec 64) : BytesClosed (gConstI64Exp b none) :=
  bytesClosed_gConstI64Exp b none (by simp)

example (b : BitVec 64) :
    ∃ bs, Silmaril.Wasm.Binaryen.Exe.encodeModule? (gConstI64Exp b none) = .ok bs :=
  (gConstI64Exp_encode_ok_iff b none).mpr (fun _ h => by cases h)

/-! ## An escaped, non-ASCII export name -/

theorem name_ne_run : ("g\"é" : String) ≠ "run" := by decide

theorem name_size : ("g\"é" : String).utf8ByteSize = 4 := by decide

theorem name_fits : ∀ n, some ("g\"é" : String) = some n → n.utf8ByteSize < 2 ^ 32 ∧
    n.utf8ByteSize + (Silmaril.Wasm.Binaryen.Exe.encU n.utf8ByteSize).length + 9 < 2 ^ 32 := by
  intro n h
  cases h
  have h5 := Silmaril.Wasm.Binaryen.Exe.encU_length_le_five
    (n := ("g\"é" : String).utf8ByteSize) (by rw [name_size]; decide)
  rw [name_size] at h5 ⊢
  omega

example (b : BitVec 64) :
    Convert.decompile (gConstI64Exp b (some "g\"é")) = .ok (gConstI64ExpAst b "g\"é") :=
  decompile_gConstI64Exp b _ name_ne_run

example (b : BitVec 64) :
    RoundTrip.pipeline (gConstI64Exp b (some "g\"é")) = .ok (gConstI64Exp b (some "g\"é")) :=
  gConstI64Exp_pipeline b _ (by simp)

example (b : BitVec 64) :
    ∃ bs, Silmaril.Wasm.Binaryen.Exe.encodeModule? (gConstI64Exp b (some "g\"é")) = .ok bs ∧
      ∀ bytes : ByteArray,
        Silmaril.Wasm.Binary.Core.Decode.decodeModule bytes = .ok (gConstI64Exp b (some "g\"é")) →
        ∃ d s p, Convert.decompileBytes bytes = .ok d ∧ Render.render d = .ok s ∧
          parseString s = .ok p ∧ compileCore p = .ok (gConstI64Exp b (some "g\"é")) ∧
          (compileCore p >>= Silmaril.Wasm.Binaryen.Exe.encodeModule?) = .ok bs ∧
          Silmaril.Wasm.Binary.Core.canonical? bytes = some bs :=
  gConstI64Exp_bytesClosed_encoded b _ (by simp) name_fits

/-! ## The extremes `-2 ^ 63` and `2 ^ 63 - 1` -/

example : RoundTrip.pipeline (gConstI64Exp (BitVec.ofInt 64 (-2 ^ 63)) (some "g\"é")) =
    .ok (gConstI64Exp (BitVec.ofInt 64 (-2 ^ 63)) (some "g\"é")) :=
  gConstI64Exp_pipeline _ _ (by simp)

example : RoundTrip.pipeline (gConstI64Exp (BitVec.ofInt 64 (2 ^ 63 - 1)) (some "g\"é")) =
    .ok (gConstI64Exp (BitVec.ofInt 64 (2 ^ 63 - 1)) (some "g\"é")) :=
  gConstI64Exp_pipeline _ _ (by simp)

example : RoundTrip.pipeline (gConstI64Exp (BitVec.ofInt 64 (-2 ^ 63)) none) =
    .ok (gConstI64Exp (BitVec.ofInt 64 (-2 ^ 63)) none) :=
  gConstI64Exp_pipeline _ _ (by simp)

example : RoundTrip.pipeline (gConstI64Exp (BitVec.ofInt 64 (2 ^ 63 - 1)) (some "max")) =
    .ok (gConstI64Exp (BitVec.ofInt 64 (2 ^ 63 - 1)) (some "max")) :=
  gConstI64Exp_pipeline _ _ (by simp)

example : BytesClosed (gConstI64Exp (BitVec.ofInt 64 (-2 ^ 63)) (some "g\"é")) :=
  bytesClosed_gConstI64Exp _ _ (by simp)

example : BytesClosed (gConstI64Exp (BitVec.ofInt 64 (2 ^ 63 - 1)) (some "g\"é")) :=
  bytesClosed_gConstI64Exp _ _ (by simp)

end Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstI64ExpRoundTripTests
