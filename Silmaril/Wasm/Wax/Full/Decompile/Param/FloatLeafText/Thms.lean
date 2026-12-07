module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.FloatLeafText.Defs
public import Silmaril.Wasm.Wax.Full.LexInt.RunSeg.Defs
public import Silmaril.Wasm.Wax.Full.Render.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamFloatLeafText

/-! # Float leaves: production render, then production lex, to the parser's token schema

This is the symbolic renderer→lexer bridge for `FloatLeafParse.operand_fleafKinds`'s token
schema `fleafKinds t p b`. It holds for every float type, level and bit pattern: zero, `-0`,
subnormal, normal, `±inf` and NaN with any payload.

* `render_fleaf`: production `Render.expr n p (floatWax t b)` prints exactly `fleafText t p b`.
* `seg_fleaf`: production `lex` reads `fleafText t p b`, at any position in any source and before
  a `FleafFollow` scalar, as exactly the token kinds `fleafKinds t p b`, as a `RunSeg` segment.
  That scalar is a space, `)` or `;`, or `.` after a parenthesized leaf.

* `seg_floatLit_dot`: a float magnitude of every class (`floatMagnitude e m bits`: hex,
  `inf`, `nan:0x…`) followed by `.` is one `floatMagTok` token. `FloatStop` excludes `.`, so
  `LexInt.seg_floatLit` does not cover this case; the production lexer does.
* `seg_frecv_dot`: a float method receiver (`fleafText t Render.pPostfix b`) followed by `.`
  lexes to exactly `fleafKinds t Render.pPostfix b`. That is the token schema of
  `FloatRecvParse.operand_frecv`.

It reuses the lexer lane's float scanner (`LexInt.seg_floatLit`) and segment steps. The `f32`
window is the constant-module proof's segment, with a general follower.

Scope: a leaf's text segment. Placing it in a whole expression or module text and closing the
`lex` run is up to the consumer (`StmtRun`, `RunSeg.finish`). There is no typing or elaboration
claim.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.FloatLeafText

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param Silmaril.Wasm.Wax.Full.LexInt

/-- **Render** a float leaf at level `p`. -/
theorem render_fleaf (n p : Nat) (t : Silmaril.Wasm.FloatType) (b : BitVec t.width) :
    Render.expr n p (floatWax t b) = .ok (String.ofList (fleafText t p b)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FloatLeafText.render_fleaf n p t b

/-- **Lex** a float leaf at level `p` to the parser's token schema `fleafKinds t p b`. -/
theorem seg_fleaf (t : Silmaril.Wasm.FloatType) (p : Nat) (b : BitVec t.width)
    {src : LexSource} {pre post : List Char} {c : Char}
    (h : src.chars.toList = pre ++ fleafText t p b ++ c :: post) (hc : FleafFollow t p b c) :
    ∃ n, RunSeg src pre.length (pre.length + (fleafText t p b).length) n (fleafKinds t p b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FloatLeafText.seg_fleaf t p b h hc

/-- **A float magnitude before `.`**, as one token. -/
theorem seg_floatLit_dot (e m bits : Nat) {src : LexSource} {pre post : List Char}
    (h : src.chars.toList = pre ++ (Decompile.Convert.floatMagnitude e m bits).toList ++
      '.' :: post) :
    RunSeg src pre.length (pre.length + (Decompile.Convert.floatMagnitude e m bits).length) 1
      [floatMagTok (Decompile.Convert.floatMagnitude e m bits)] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FloatLeafText.seg_floatLit_dot e m bits h

/-- **A float method receiver before `.`**, lexed to the receiver cursor's token schema. -/
theorem seg_frecv_dot (t : Silmaril.Wasm.FloatType) (b : BitVec t.width) {src : LexSource}
    {pre post : List Char}
    (h : src.chars.toList = pre ++ fleafText t Render.pPostfix b ++ '.' :: post) :
    ∃ n, RunSeg src pre.length (pre.length + (fleafText t Render.pPostfix b).length) n
      (fleafKinds t Render.pPostfix b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FloatLeafText.seg_frecv_dot t b h

end Silmaril.Wasm.Wax.Full.Decompile.Param.FloatLeafText
