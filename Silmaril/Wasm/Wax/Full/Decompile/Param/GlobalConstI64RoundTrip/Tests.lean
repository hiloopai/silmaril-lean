module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstI64RoundTrip.Thms
public import Silmaril.Wasm.Wax.Full.LexInt.GConstI64.Thms
public import Silmaril.Wasm.Verify.Kernel.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerLitI64.Thms

/-! # Statement checks and samples for the immutable `i64` constant-global module

* The headline statements, at a symbolic `b` and at the `i64` extremes. The signed minimum
  `-2⁶³` and the maximum `2⁶³ - 1` have 19-digit magnitudes, beyond `0xFFFFFFFF`, so their
  initializers elaborate as `.largeInt` literals.
* The rendered source of `-2⁶³`, through `intSpelling_i64_min`.
* Byte identity versus byte equivalence at `b = 42`, as in `GlobalConstRoundTrip.Tests`:
  `canonBytes` is the encoder's 44-byte output, and `altBytes` adds an empty custom section
  `"x"`. The decoder reads both to `gConstI64 42`; the canonical re-encoding of the latter is
  `canonBytes`, not `altBytes`. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstI64RoundTripTests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.RoundTrip

/-! ## Statement checks -/

example (b : BitVec 64) : RoundTrip.pipeline (gConstI64 b) = .ok (gConstI64 b) :=
  gConstI64_pipeline b

example : RoundTrip.pipeline (gConstI64 (BitVec.ofInt 64 (-2 ^ 63))) =
    .ok (gConstI64 (BitVec.ofInt 64 (-2 ^ 63))) :=
  gConstI64_pipeline _

example : RoundTrip.pipeline (gConstI64 (BitVec.ofInt 64 (2 ^ 63 - 1))) =
    .ok (gConstI64 (BitVec.ofInt 64 (2 ^ 63 - 1))) :=
  gConstI64_pipeline _

example (b : BitVec 64) : BytesClosed (gConstI64 b) := bytesClosed_gConstI64 b

example (b : BitVec 64) :
    ∃ bs, Silmaril.Wasm.Binaryen.Exe.encodeModule? (gConstI64 b) = .ok bs ∧
      ∀ bytes : ByteArray, Silmaril.Wasm.Binary.Core.Decode.decodeModule bytes = .ok (gConstI64 b) →
        ∃ d s p, Convert.decompileBytes bytes = .ok d ∧ Render.render d = .ok s ∧
          parseString s = .ok p ∧ compileCore p = .ok (gConstI64 b) ∧
          (compileCore p >>= Silmaril.Wasm.Binaryen.Exe.encodeModule?) = .ok bs ∧
          Silmaril.Wasm.Binary.Core.canonical? bytes = some bs :=
  gConstI64_bytesClosed_encoded b

example (b : BitVec 64) : Convert.decompile (gConstI64 b) = .ok (gConstI64Ast b) :=
  decompile_gConstI64 b

example (b : BitVec 64) :
    lex (gConstI64Text b).toUTF8 =
      .ok (gConstI64Toks (decide (b.toInt < 0)) (toString b.toInt.natAbs)) :=
  LexInt.lex_gConstI64Text b

example (b : BitVec 64) (ls : ConstLocs) (gl : GReadLocs) :
    Lower.lowerModule (gConstI64AstAt b ls gl) =
      .ok (gConstI64Lowered (Decompile.Literal.intSpelling b)) :=
  lowerModule_gConstI64AstAt b ls gl

example (b : BitVec 64) :
    resolveToCore (gConstI64Lowered (Literal.intSpelling b)) = .ok (gConstI64 b) :=
  resolveToCore_gConstI64Lowered_intSpelling b

/-! ## The signed minimum's source -/

example : gConstI64Text (BitVec.ofInt 64 (-2 ^ 63)) =
    "type t_0 = fn() -> i64;\nconst g_0: i64 = " ++ ("-" ++ toString (2 ^ 63 : Nat)) ++
      ";\n#[export = \"run\"]\nfn f_0: t_0() -> i64 {\n    g_0;\n}\n" := by
  rw [gConstI64Text, intSpelling_i64_min]

/-! ## Byte identity versus byte equivalence at `b = 42` -/

def canonBytes : List UInt8 :=
  [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00,
   1, 5, 1, 0x60, 0, 1, 0x7E,
   3, 2, 1, 0,
   6, 6, 1, 0x7E, 0x00, 0x42, 42, 0x0B,
   7, 7, 1, 3, 0x72, 0x75, 0x6E, 0x00, 0x00,
   0x0A, 6, 1, 4, 0x00, 0x23, 0x00, 0x0B]

def altBytes : List UInt8 := canonBytes ++ [0, 2, 1, 120]

theorem canon_encode :
    (Silmaril.Wasm.Binaryen.Exe.encodeModule? (gConstI64 42)).toOption = some canonBytes := by
  decide +kernel

theorem alt_decode :
    Silmaril.Wasm.Binary.Core.Decode.decodeModule ⟨altBytes.toArray⟩ = .ok (gConstI64 42) := by
  kernel_rfl

/-- The non-canonical input closes, and its canonical form is `canonBytes`, not itself. -/
theorem alt_canonical_not_identity :
    Silmaril.Wasm.Binary.Core.canonical? ⟨altBytes.toArray⟩ = some canonBytes ∧
      canonBytes ≠ altBytes := by
  obtain ⟨bs, he, h⟩ := gConstI64_bytesClosed_encoded 42
  obtain ⟨-, -, -, -, -, -, -, -, hc⟩ := h _ alt_decode
  have : bs = canonBytes := by
    have := canon_encode
    rw [he] at this
    exact Option.some.inj this
  subst this
  exact ⟨hc, by decide⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstI64RoundTripTests
