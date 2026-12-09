module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.TypeRoundTrip.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FnRoundTrip.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamTypeRoundTrip

/-! # The type declaration in the end-to-end source round trip

The field is `type t_0 = fn() -> i32;`, the type the exported constant functions of #9444 use.
This topic closes the seam #9444 named: until now the type line's lexer segment
(`LexInt.ManyConst.seg_type`) was stated only at text offset `0`.

* `seg_type_at` (proof module): the same lexer run, now at **any** offset `pre.length` with any
  suffix. It is the `ManyConst` proof restated, with no new lexer steps.
* `textSeg_typeI32`: hence the type line is a context-free `TextSeg` to `ManyParse.typeKinds`.
* `fieldRT_typeI32`: the full `FieldRT` contract:
  * render is proved by evaluation of `Render.field`;
  * the parser cursor is `ManyParse.frun_moduleField_type`, relocated by `ManyParse.reloc_type`.
* `parseString_render_mixedTy`: any interleaving of the type declaration with function imports,
  global imports, `i32`/`i64` constant globals and exported constant functions round-trips through
  production render and `parseString`, up to locations. In particular this covers the decompiler's
  own `manyConstAst` shape, type line first.

**Scope.** Structural only, at the source level. Only the one type `fn() -> i32`, named `t_0`.
No name resolution, validation or lowering claim, and no production change.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.TypeRoundTrip

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip
open Silmaril.Wasm.Wax.Full.Decompile.Param.ImportFieldParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalRoundTrip
open Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalI64RoundTrip

/-- The type line is a context-free lexer segment. -/
theorem textSeg_typeI32 : TextSeg typeI32Text typeKinds :=
  Proofs.Wasm.Wax.Full.Decompile.Param.TypeRoundTrip.textSeg_typeI32

/-- **The round-trip contract of `type t_0 = fn() -> i32;`.** -/
theorem fieldRT_typeI32 : FieldRT typeI32Seg typeI32Text :=
  Proofs.Wasm.Wax.Full.Decompile.Param.TypeRoundTrip.fieldRT_typeI32

/-- **The type declaration with imports, constant globals and constant functions** round-trips
through production render and parse. -/
theorem parseString_render_mixedTy (rts : List (FieldSeg × String))
    (h : ∀ p ∈ rts, (∃ m f t, IdentOk f ':' = true ∧ IdentOk t ';' = true ∧
        p = (fnImportSeg m f t, fnImportText m f t)) ∨
      (∃ m isMut g T, IdentOk g ':' = true ∧
        p = (globalImportSeg m isMut g T, globalImportText m isMut g T)) ∨
      (∃ isMut g b, IdentOk g ':' = true ∧
        p = (i32GlobalSeg isMut g b, i32GlobalText isMut g b)) ∨
      (∃ isMut g b, IdentOk g ':' = true ∧
        p = (i64GlobalSeg isMut g b, i64GlobalText isMut g b)) ∨
      (∃ i name b, p = (constFnSeg i name b, fnFieldText i (Literal.intSpelling b) name)) ∨
      p = (typeI32Seg, typeI32Text)) :
    ∃ s p, Render.render (rts.map (fun p => p.1.target)) = .ok s ∧ parseString s = .ok p ∧
      relocModule Loc.dummy p = rts.map (fun p => p.1.target) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.TypeRoundTrip.parseString_render_mixedTy rts
    (fun p hp => by
      rcases h p hp with h1 | h2 | h3 | h4 | h5 | h6
      · exact .inl (.inl (.inl (.inl h1)))
      · exact .inl (.inl (.inl (.inr (.inl h2))))
      · exact .inl (.inl (.inl (.inr (.inr h3))))
      · exact .inl (.inl (.inr h4))
      · exact .inl (.inr h5)
      · exact .inr h6)

end Silmaril.Wasm.Wax.Full.Decompile.Param.TypeRoundTrip
