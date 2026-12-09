module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.UntypedGlobalRoundTrip.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.UntypedGlobalParse.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalRoundTrip.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamUntypedGlobalRoundTrip

/-! # The untyped `i32` literal global in the end-to-end source round trip

This is the text-level companion of `UntypedGlobalParse` (#9493). The field is
`let|const g = <lit>;`, with no `: valtype` and no attributes. The literal is the decompiler's
`i32` literal `litWax .i32 b`, for every `b : BitVec 32` and both signs, printed as
`LexInt.signedChars b` (for example `-5` or `7`).

* `textSeg_untypedI32Global`: the rendered line is a context-free lexer segment. It reuses #9438's
  keyword, identifier and literal lexer steps.
* `render_untypedI32Global`: production `Render.field` prints exactly `untypedI32GlobalText`. When
  the type is `none` it omits `: T`.
* `fieldRT_untypedI32Global`: the full `FieldRT` contract. The parser side is #9493's
  `untypedI32GlobalSeg_ok`.
* `parseString_render_mixedUntyped`: untyped `i32` globals compose with **any** fields that have
  a `FieldRT` contract. The module round-trips through production render and `parseString`
  (= `parseBytes` on the UTF-8), up to locations.

**Explicit premises and bounds.**
* **Identifier spelling.** `IdentOk g ' '`: a plain ASCII identifier that is not a keyword or
  fixed token and contains no backslash. The space that follows it in the text ends it.
* **Literal coverage.** Only the decompiler's `i32` literal. The `i64` literal (the
  `untypedI64GlobalSeg` instance at the token level), floats, other expressions and attributed
  untyped globals are not covered here.

Structural only. No production change.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.UntypedGlobalRoundTrip

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip
open Silmaril.Wasm.Wax.Full.Decompile.Param.UntypedGlobalParse

/-- The rendered untyped global line is a context-free lexer segment. -/
theorem textSeg_untypedI32Global (isMut : Bool) (g : String) (b : BitVec 32)
    (hg : IdentOk g ' ' = true) :
    TextSeg (untypedI32GlobalText isMut g b) (untypedGlobalToks isMut g (signedKinds b)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.UntypedGlobalRoundTrip.textSeg_untypedI32Global
    isMut g b hg

/-- Production `Render.field` prints the untyped global as `untypedI32GlobalText`. -/
theorem render_untypedI32Global (isMut : Bool) (g : String) (b : BitVec 32) :
    Render.field (untypedI32GlobalSeg isMut g b).target.desc =
      .ok (untypedI32GlobalText isMut g b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.UntypedGlobalRoundTrip.render_untypedI32Global isMut g b

/-- **The round-trip contract of the untyped `i32` literal global.** -/
theorem fieldRT_untypedI32Global (isMut : Bool) (g : String) (b : BitVec 32)
    (hg : IdentOk g ' ' = true) :
    FieldRT (untypedI32GlobalSeg isMut g b) (untypedI32GlobalText isMut g b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.UntypedGlobalRoundTrip.fieldRT_untypedI32Global
    isMut g b hg

/-- **Untyped `i32` globals mixed with any fields that have round-trip contracts.** -/
theorem parseString_render_mixedUntyped (rts : List (FieldSeg × String))
    (h : ∀ p ∈ rts, FieldRT p.1 p.2 ∨
      ∃ isMut g b, IdentOk g ' ' = true ∧
        p = (untypedI32GlobalSeg isMut g b, untypedI32GlobalText isMut g b)) :
    ∃ s p, Render.render (rts.map (fun p => p.1.target)) = .ok s ∧ parseString s = .ok p ∧
      relocModule Loc.dummy p = rts.map (fun p => p.1.target) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.UntypedGlobalRoundTrip.parseString_render_mixedUntyped
    rts h

end Silmaril.Wasm.Wax.Full.Decompile.Param.UntypedGlobalRoundTrip
