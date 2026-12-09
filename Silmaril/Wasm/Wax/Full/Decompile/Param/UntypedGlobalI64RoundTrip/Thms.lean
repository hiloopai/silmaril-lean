module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.UntypedGlobalI64RoundTrip.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.UntypedGlobalParse.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalI64RoundTrip.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamUntypedGlobalI64RoundTrip

/-! # The untyped `i64` literal global in the end-to-end source round trip

This is the `i64` companion of `UntypedGlobalRoundTrip` (#9495). The field is
`let|const g = (<lit> : i64);`, with no `: valtype` on the global and no attributes. The literal is
the decompiler's `litWax .i64 b`, for every `b : BitVec 64` and both signs.

**Same domain as the typed `i64` global (#9442).** The renderer prints the initializer through the
same `Render.expr 0 pAssign` call, so the text is `LexInt.leafText .i64 2 b`: parenthesized and
ascribed. That inner `: i64` is part of the literal, not a type on the global; the global's type
is `none`.

* `textSeg_untypedI64Global`: the rendered line is a context-free lexer segment. It reuses
  #9442's `LexInt.seg_leaf` path and #9438's keyword and identifier steps.
* `render_untypedI64Global`: production `Render.field` prints exactly `untypedI64GlobalText`.
* `fieldRT_untypedI64Global`: the full `FieldRT` contract. The parser side is #9493's
  `untypedI64GlobalSeg_ok`.
* `parseString_render_mixedUntyped64`: untyped `i64` globals compose with **any** fields that
  have a `FieldRT` contract (e.g. `fieldRT_untypedI32Global`). The module round-trips through
  production render and `parseString` (= `parseBytes` on the UTF-8), up to locations.

**Explicit premises and bounds.**
* **Identifier spelling.** `IdentOk g ' '`, as for the untyped `i32` global.
* **Literal coverage.** Only the decompiler's `i64` literal. Floats, other expressions and
  attributed untyped globals are not covered.

Structural only. No production change.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.UntypedGlobalI64RoundTrip

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip
open Silmaril.Wasm.Wax.Full.Decompile.Param.UntypedGlobalParse

/-- The rendered untyped `i64` global line is a context-free lexer segment. -/
theorem textSeg_untypedI64Global (isMut : Bool) (g : String) (b : BitVec 64)
    (hg : IdentOk g ' ' = true) :
    TextSeg (untypedI64GlobalText isMut g b) (untypedGlobalToks isMut g (leafKinds .i64 2 b)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.UntypedGlobalI64RoundTrip.textSeg_untypedI64Global
    isMut g b hg

/-- Production `Render.field` prints the untyped `i64` global as `untypedI64GlobalText`. -/
theorem render_untypedI64Global (isMut : Bool) (g : String) (b : BitVec 64) :
    Render.field (untypedI64GlobalSeg isMut g b).target.desc =
      .ok (untypedI64GlobalText isMut g b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.UntypedGlobalI64RoundTrip.render_untypedI64Global
    isMut g b

/-- **The round-trip contract of the untyped `i64` literal global.** -/
theorem fieldRT_untypedI64Global (isMut : Bool) (g : String) (b : BitVec 64)
    (hg : IdentOk g ' ' = true) :
    FieldRT (untypedI64GlobalSeg isMut g b) (untypedI64GlobalText isMut g b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.UntypedGlobalI64RoundTrip.fieldRT_untypedI64Global
    isMut g b hg

/-- **Untyped `i64` globals mixed with any fields that have round-trip contracts.** -/
theorem parseString_render_mixedUntyped64 (rts : List (FieldSeg × String))
    (h : ∀ p ∈ rts, FieldRT p.1 p.2 ∨
      ∃ isMut g b, IdentOk g ' ' = true ∧
        p = (untypedI64GlobalSeg isMut g b, untypedI64GlobalText isMut g b)) :
    ∃ s p, Render.render (rts.map (fun p => p.1.target)) = .ok s ∧ parseString s = .ok p ∧
      relocModule Loc.dummy p = rts.map (fun p => p.1.target) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.UntypedGlobalI64RoundTrip.parseString_render_mixedUntyped64
    rts h

end Silmaril.Wasm.Wax.Full.Decompile.Param.UntypedGlobalI64RoundTrip
