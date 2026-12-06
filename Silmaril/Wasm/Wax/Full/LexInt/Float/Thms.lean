module

public import Silmaril.Wasm.Wax.Full.LexInt.Float.Defs
public import Silmaril.Wasm.Wax.Full.LexInt.RunSeg.Defs
public import Silmaril.Wasm.Wax.Full.LexInt.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Convert.Defs
import Silmaril.Proofs.Wasm.Wax.Full.LexInt.Float

/-! # Float literal spellings in the production lexer

Scanner lemmas for the float magnitudes the decompiler emits (`Convert.floatMagnitude`). Each is
about the production `Lex.step` at any scalar index, with any suffix, and an explicit follower:

* `step_hex`: a finite hexadecimal float `0x H [. F] p ± E` (`HexShape`), followed by a scalar
  that ends a decimal exponent (`IntStop`), is one `.float` token with its exact spelling. The
  float rule's longest match ends exactly at the end of the exponent.
* `step_nan`: `nan:0x` then a hexadecimal payload, followed by a `HexStop` scalar, is one `.float`
  token. This covers every payload, because the spelling carries no sign.
* `step_inf`: `inf`, followed by a scalar that is not an identifier character, is the keyword
  token `.inf`, not a `.float`.
* `floatMagnitude_shape`: every emitted magnitude, for all `e`, `m` and bits, is `inf`, `nan:0x`
  and a non-empty hexadecimal payload, or a `HexShape` finite float. Every finite or subnormal
  value, every NaN payload and both infinities are covered.
* `step_floatMag`: so every emitted magnitude, followed by a `FloatStop` scalar (a space, `;`
  or `)`), is one token of kind `floatMagTok mag`.
* `seg_floatLit`: with an optional sign `-`, which is a separate `.minus` token, as a run
  segment.

This is lexing only. It makes no module, parser or read-back claim.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.LexInt

open Silmaril.Wasm.Wax.Full

/-- **A finite hexadecimal float** is one `.float` token. -/
theorem step_hex {src : LexSource} {pre H F E post : List Char} {sg c : Char}
    (hs : HexShape H F E sg) (hc : IntStop c)
    (h : src.chars.toList = pre ++ hexText H F E sg ++ c :: post) :
    Lex.step src pre.length =
      .ok (some ⟨.float (String.ofList (hexText H F E sg)),
        src.loc pre.length (pre.length + (hexText H F E sg).length)⟩,
        pre.length + (hexText H F E sg).length) :=
  Proofs.Wasm.Wax.Full.LexInt.Float.step_hex hs hc h

/-- **`nan:0x` and a payload** is one `.float` token. -/
theorem step_nan {src : LexSource} {pre hs post : List Char} {c : Char} (hhs : HexRun hs)
    (hc : HexStop c) (h : src.chars.toList = pre ++ ("nan:0x".toList ++ hs) ++ c :: post) :
    Lex.step src pre.length =
      .ok (some ⟨.float (String.ofList ("nan:0x".toList ++ hs)),
        src.loc pre.length (pre.length + (6 + hs.length))⟩, pre.length + (6 + hs.length)) :=
  Proofs.Wasm.Wax.Full.LexInt.Float.step_nan hhs hc h

/-- **`inf`** is the keyword token. -/
theorem step_inf {src : LexSource} {pre post : List Char} {c : Char}
    (h : src.chars.toList = pre ++ ['i', 'n', 'f'] ++ c :: post) (hc : Lex.idCont c = false) :
    Lex.step src pre.length =
      .ok (some ⟨.inf, src.loc pre.length (pre.length + 3)⟩, pre.length + 3) :=
  Proofs.Wasm.Wax.Full.LexInt.Float.step_inf h hc

/-- **The emitted magnitudes**, for all `e`, `m` and bits. -/
theorem floatMagnitude_shape (e m bits : Nat) :
    let mag := Decompile.Convert.floatMagnitude e m bits
    mag = "inf" ∨ (∃ hs, HexRun hs ∧ mag.toList = "nan:0x".toList ++ hs) ∨
      ∃ H F E sg, HexShape H F E sg ∧ mag.toList = hexText H F E sg :=
  Proofs.Wasm.Wax.Full.LexInt.Float.floatMagnitude_shape e m bits

/-- **Every emitted magnitude** is one token of kind `floatMagTok`. -/
theorem step_floatMag (e m bits : Nat) {src : LexSource} {pre post : List Char} {c : Char}
    (h : src.chars.toList = pre ++ (Decompile.Convert.floatMagnitude e m bits).toList ++
      c :: post) (hc : FloatStop c) :
    Lex.step src pre.length =
      .ok (some ⟨floatMagTok (Decompile.Convert.floatMagnitude e m bits),
        src.loc pre.length (pre.length + (Decompile.Convert.floatMagnitude e m bits).length)⟩,
        pre.length + (Decompile.Convert.floatMagnitude e m bits).length) :=
  Proofs.Wasm.Wax.Full.LexInt.Float.step_floatMag e m bits h hc

/-- **A signed emitted magnitude** as a run segment. -/
theorem seg_floatLit (neg : Bool) (e m bits : Nat) {src : LexSource} {pre post : List Char}
    {c : Char}
    (h : src.chars.toList = pre ++ ((if neg then ['-'] else []) ++
      (Decompile.Convert.floatMagnitude e m bits).toList) ++ c :: post) (hc : FloatStop c) :
    RunSeg src pre.length (pre.length + ((if neg then ['-'] else []) ++
      (Decompile.Convert.floatMagnitude e m bits).toList).length) (if neg then 2 else 1)
      ((if neg then [.minus] else []) ++
        [floatMagTok (Decompile.Convert.floatMagnitude e m bits)]) :=
  Proofs.Wasm.Wax.Full.LexInt.Float.seg_floatLit neg e m bits h hc

end Silmaril.Wasm.Wax.Full.LexInt
