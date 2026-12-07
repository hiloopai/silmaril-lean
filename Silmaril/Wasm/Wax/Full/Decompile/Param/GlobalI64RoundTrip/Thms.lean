module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalI64RoundTrip.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalRoundTrip.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamGlobalI64RoundTrip

/-! # The defined `i64` constant global in the end-to-end source round trip

The `i64` companion of `GlobalRoundTrip` (#9438), whose statements are unchanged. The field is
`let|const g: i64 = (<lit> : i64);`, where the literal is the decompiler's `litWax .i64 b`, for
every `b : BitVec 64` and both signs. The renderer always prints it parenthesized and ascribed
(`LexInt.leafText .i64`).

**No new lexical lemma was needed.** The production spelling `(±digits : i64)` and its `;`
follower are covered by the existing `LexInt.seg_leaf` (`LeafFollow` holds for `;`).

* `exprCursor_i64Lit`: the literal is an expression cursor before `;`, at fuel offset `6`. This
  reuses `CTreeParse.expr_i64_lit`; `leafKinds .i64` is `CTreeParse.i64LitKinds`.
* `textSeg_i64Global`: the rendered line is a context-free lexer segment. This reuses
  `LexInt.seg_leaf`, plus #9422's identifier and keyword steps.
* `fieldRT_i64Global`: the full `FieldRT` contract, rendering through `LexInt.render_litWax`.
* `parseString_render_mixed64`: any interleaving of function imports, global imports, and `i32`
  and `i64` constant globals round-trips through production render and `parseString`, up to
  locations.

**Bounds.**
* Global names satisfy the same `IdentOk g ':'` as for `i32`.
* The initializer is a single literal.
* Not covered: `f32`/`f64` or tree initializers, attributes, untyped globals and non-ASCII text.

No production change.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalI64RoundTrip

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip
open Silmaril.Wasm.Wax.Full.Decompile.Param.ImportFieldParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalRoundTrip

/-- The decompiler's `i64` literal is an expression cursor before `;`. -/
theorem exprCursor_i64Lit (b : BitVec 64) :
    ExprCursor (leafKinds .i64 2 b) 6 (litWax .i64 b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GlobalI64RoundTrip.exprCursor_i64Lit b

/-- The rendered `i64` global line is a context-free lexer segment. -/
theorem textSeg_i64Global (isMut : Bool) (g : String) (b : BitVec 64)
    (hg : IdentOk g ':' = true) :
    TextSeg (i64GlobalText isMut g b) (globalToks isMut g .i64 (leafKinds .i64 2 b)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GlobalI64RoundTrip.textSeg_i64Global isMut g b hg

/-- **The round-trip contract of the defined `i64` constant global.** -/
theorem fieldRT_i64Global (isMut : Bool) (g : String) (b : BitVec 64)
    (hg : IdentOk g ':' = true) : FieldRT (i64GlobalSeg isMut g b) (i64GlobalText isMut g b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GlobalI64RoundTrip.fieldRT_i64Global isMut g b hg

/-- **Imports with `i32` and `i64` constant globals** round-trip through production render and
parse. -/
theorem parseString_render_mixed64 (rts : List (FieldSeg × String))
    (h : ∀ p ∈ rts, (∃ m f t, IdentOk f ':' = true ∧ IdentOk t ';' = true ∧
        p = (fnImportSeg m f t, fnImportText m f t)) ∨
      (∃ m isMut g T, IdentOk g ':' = true ∧
        p = (globalImportSeg m isMut g T, globalImportText m isMut g T)) ∨
      (∃ isMut g b, IdentOk g ':' = true ∧
        p = (i32GlobalSeg isMut g b, i32GlobalText isMut g b)) ∨
      (∃ isMut g b, IdentOk g ':' = true ∧
        p = (i64GlobalSeg isMut g b, i64GlobalText isMut g b))) :
    ∃ s p, Render.render (rts.map (fun p => p.1.target)) = .ok s ∧ parseString s = .ok p ∧
      relocModule Loc.dummy p = rts.map (fun p => p.1.target) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GlobalI64RoundTrip.parseString_render_mixed64 rts
    (fun p hp => by
      rcases h p hp with h1 | h2 | h3 | h4
      · exact .inl (.inl h1)
      · exact .inl (.inr (.inl h2))
      · exact .inl (.inr (.inr h3))
      · exact .inr h4)

end Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalI64RoundTrip
