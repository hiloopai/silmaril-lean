module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstExpRoundTrip.Thms
public import Silmaril.Wasm.Wax.Full.LexInt.GConstExp.Thms

/-! # Statement checks and samples for the exported constant-global module

* The headline statements at a symbolic `b` and `exp`.
* The `none` case is `gConstI32 b`, and its fixed point is the merged one.
* The name `"g\"é"`, with a quote and a two-byte UTF-8 character: decompile, its
  UTF-8 size, the fixed point and positive byte closure. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstExpRoundTripTests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.RoundTrip

/-! ## Statement checks -/

example (b : BitVec 32) (exp : Option String) (hexp : exp ≠ some "run") :
    RoundTrip.pipeline (gConstI32Exp b exp) = .ok (gConstI32Exp b exp) :=
  gConstI32Exp_pipeline b exp hexp

example (b : BitVec 32) (exp : Option String) (hexp : exp ≠ some "run") :
    BytesClosed (gConstI32Exp b exp) :=
  bytesClosed_gConstI32Exp b exp hexp

example (b : BitVec 32) (exp : Option String) (hexp : exp ≠ some "run")
    (hsz : ∀ n, exp = some n → n.utf8ByteSize + 14 < 2 ^ 32) :
    ∃ bs, Silmaril.Wasm.Binaryen.Exe.encodeModule? (gConstI32Exp b exp) = .ok bs ∧
      ∀ bytes : ByteArray,
        Silmaril.Wasm.Binary.Core.Decode.decodeModule bytes = .ok (gConstI32Exp b exp) →
        ∃ d s p, Convert.decompileBytes bytes = .ok d ∧ Render.render d = .ok s ∧
          parseString s = .ok p ∧ compileCore p = .ok (gConstI32Exp b exp) ∧
          (compileCore p >>= Silmaril.Wasm.Binaryen.Exe.encodeModule?) = .ok bs ∧
          Silmaril.Wasm.Binary.Core.canonical? bytes = some bs :=
  gConstI32Exp_bytesClosed_encoded b exp hexp hsz

example (b : BitVec 32) (n : String) (hn : n ≠ "run") :
    Convert.decompile (gConstI32Exp b (some n)) = .ok (gConstExpAst b n) :=
  decompile_gConstI32Exp b n hn

example (b : BitVec 32) (n : String) :
    lex (gConstExpText b n).toUTF8 =
      .ok (gConstExpToks n (decide (b.toInt < 0)) (toString b.toInt.natAbs)) :=
  LexInt.lex_gConstExpText b n

example (b : BitVec 32) (n : String) (ls : ConstLocs) (gl : GReadLocs) (el : ExpLocs)
    (hn : n ≠ "run") :
    RoundTrip.compileCore (gConstExpAstAt b n ls gl el) = .ok (gConstI32Exp b (some n)) :=
  gConstI32Exp_compileCore_located b n ls gl el hn

/-! ## No export is the merged module -/

example (b : BitVec 32) : gConstI32Exp b none = gConstI32 b := rfl

example (b : BitVec 32) : RoundTrip.pipeline (gConstI32Exp b none) = .ok (gConstI32 b) :=
  gConstI32Exp_pipeline b none (by simp)

example (b : BitVec 32) : BytesClosed (gConstI32Exp b none) :=
  bytesClosed_gConstI32Exp b none (by simp)

/-! ## An escaped, non-ASCII export name -/

theorem name_ne_run : ("g\"é" : String) ≠ "run" := by decide

theorem name_size : ("g\"é" : String).utf8ByteSize = 4 := by decide

example (b : BitVec 32) :
    Convert.decompile (gConstI32Exp b (some "g\"é")) = .ok (gConstExpAst b "g\"é") :=
  decompile_gConstI32Exp b _ name_ne_run

example (b : BitVec 32) :
    RoundTrip.pipeline (gConstI32Exp b (some "g\"é")) = .ok (gConstI32Exp b (some "g\"é")) :=
  gConstI32Exp_pipeline b _ (by simp)

example : RoundTrip.pipeline (gConstI32Exp (BitVec.ofInt 32 (-2 ^ 31)) (some "g\"é")) =
    .ok (gConstI32Exp (BitVec.ofInt 32 (-2 ^ 31)) (some "g\"é")) :=
  gConstI32Exp_pipeline _ _ (by simp)

example (b : BitVec 32) :
    ∃ bs, Silmaril.Wasm.Binaryen.Exe.encodeModule? (gConstI32Exp b (some "g\"é")) = .ok bs ∧
      ∀ bytes : ByteArray,
        Silmaril.Wasm.Binary.Core.Decode.decodeModule bytes = .ok (gConstI32Exp b (some "g\"é")) →
        ∃ d s p, Convert.decompileBytes bytes = .ok d ∧ Render.render d = .ok s ∧
          parseString s = .ok p ∧ compileCore p = .ok (gConstI32Exp b (some "g\"é")) ∧
          (compileCore p >>= Silmaril.Wasm.Binaryen.Exe.encodeModule?) = .ok bs ∧
          Silmaril.Wasm.Binary.Core.canonical? bytes = some bs :=
  gConstI32Exp_bytesClosed_encoded b _ (by simp)
    (fun n h => by cases h; rw [name_size]; decide)

end Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstExpRoundTripTests
