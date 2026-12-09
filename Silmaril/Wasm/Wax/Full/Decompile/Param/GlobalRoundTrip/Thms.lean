module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalRoundTrip.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamGlobalRoundTrip

/-! # A defined global in the end-to-end source round trip

This extends #9422's mixed-field round trip (production `Render.render` → `lex` → `parseString`)
beyond imports, with its first *definition* field. The field is the constant global
`let|const g: i32 = <lit>;`, where `<lit>` is the decompiler's `i32` literal `litWax .i32 b`, for
every `b : BitVec 32` and both signs, with no attributes.

* `exprCursor_i32Lit`: the literal is an expression cursor before `;`, at fuel offset `4`. This
  reuses `CTreeParse.expr_i32_lit`/`expr_i32_neg_lit`.
* `textSeg_i32Global`: the rendered line is a context-free lexer segment. This reuses
  `LexInt.seg_signed` for the sign and digits, and #9422's identifier and keyword steps.
* `fieldRT_i32Global`: the full `FieldRT` contract (render, ASCII, lexer segment, parser segment).
  Rendering uses `LexInt.render_litWax`; at precedence `pAssign` the literal is not parenthesized.
* `parseString_render_mixed`: any interleaving of function imports, global imports and these
  globals round-trips through production render and `parseString`, up to locations.

**Bounds.**
* Global names satisfy `IdentOk g ':'`, the decidable one-token identifier condition of
  `FieldRoundTrip`.
* The type is `i32` only.
* The initializer is a single literal.
* Not covered: `f64` or tree initializers, exported (attributed) globals, untyped globals and
  non-ASCII text.

No production change.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalRoundTrip

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip
open Silmaril.Wasm.Wax.Full.Decompile.Param.ImportFieldParse

/-- The decompiler's `i32` literal is an expression cursor before `;`. -/
theorem exprCursor_i32Lit (b : BitVec 32) : ExprCursor (signedKinds b) 4 (litWax .i32 b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GlobalRoundTrip.exprCursor_i32Lit b

/-- The rendered global line is a context-free lexer segment. -/
theorem textSeg_i32Global (isMut : Bool) (g : String) (b : BitVec 32)
    (hg : IdentOk g ':' = true) :
    TextSeg (i32GlobalText isMut g b) (globalToks isMut g .i32 (signedKinds b)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GlobalRoundTrip.textSeg_i32Global isMut g b hg

/-- **The round-trip contract of the defined `i32` constant global.** -/
theorem fieldRT_i32Global (isMut : Bool) (g : String) (b : BitVec 32)
    (hg : IdentOk g ':' = true) : FieldRT (i32GlobalSeg isMut g b) (i32GlobalText isMut g b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GlobalRoundTrip.fieldRT_i32Global isMut g b hg

/-- **A mixed definition and import module** round-trips through production render and parse. -/
theorem parseString_render_mixed (rts : List (FieldSeg × String))
    (h : ∀ p ∈ rts, (∃ m f t, IdentOk f ':' = true ∧ IdentOk t ';' = true ∧
        p = (fnImportSeg m f t, fnImportText m f t)) ∨
      (∃ m isMut g T, IdentOk g ':' = true ∧
        p = (globalImportSeg m isMut g T, globalImportText m isMut g T)) ∨
      (∃ isMut g b, IdentOk g ':' = true ∧
        p = (i32GlobalSeg isMut g b, i32GlobalText isMut g b))) :
    ∃ s p, Render.render (rts.map (fun p => p.1.target)) = .ok s ∧ parseString s = .ok p ∧
      relocModule Loc.dummy p = rts.map (fun p => p.1.target) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GlobalRoundTrip.parseString_render_mixed rts h

end Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalRoundTrip
