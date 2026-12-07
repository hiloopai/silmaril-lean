module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeResRoundTrip.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeResParse.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeRoundTrip.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamFuncTypeResRoundTrip

/-! # Function-type declarations with any number of results: text level

The text-level companion of `FuncTypeResParse` (#9460), which works at the token level. This
topic covers what production `Render.field` prints for `typeDeclRTarget tn ps rs` and how that
text lexes, for **zero, one or several** numeric results:
* `type tn = fn(…);` for no result;
* `type tn = fn(…) -> R;` for one;
* `type tn = fn(…) -> (R₁, …, Rₘ);` for several.

#9454's one-result `FuncTypeRoundTrip` API is unchanged.

* `seg_head` / `seg_resTail` (proof module): the reusable lexer segments. The head
  `type tn = fn(T₁, …, Tₖ)` is a segment before a space or `;`, and the results with the closing
  `;` and newline are a segment for every result count. The result list reuses #9454's
  `seg_tyList`.
* `textSeg_typeDeclR`: the whole declaration line is a context-free `TextSeg` to `typeDeclRToks`.
* `render_typeDeclR`: production `Render.field` prints exactly `typeDeclRText`, which checks the
  renderer's no-arrow, bare and parenthesized result spellings.
* `fieldRT_typeDeclR`: the full `FieldRT` contract.
* `parseString_render_mixedDeclR`: these declarations mixed with every earlier round-trip field
  round-trip through production render and `parseString`, up to locations.

**Bounds.**
* `IdentOk tn ' '` for the type name.
* Unnamed `SType` parameters and `SType` results, any counts.
* ASCII text.
* Not covered:
  * the parse-only spellings `-> ()` and a trailing comma;
  * named parameters, `rec`, supertypes and descriptors.

Structural only. No production change.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeResRoundTrip

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip
open Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeResParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeRoundTrip
open Silmaril.Wasm.Wax.Full.Decompile.Param.ImportFieldParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalRoundTrip
open Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalI64RoundTrip
open Silmaril.Wasm.Wax.Full.Decompile.Param.TypeRoundTrip

/-- The rendered declaration line is a context-free lexer segment. -/
theorem textSeg_typeDeclR (tn : String) (ps rs : List SType) (htn : IdentOk tn ' ' = true) :
    TextSeg (typeDeclRText tn ps rs) (typeDeclRToks tn ps rs) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FuncTypeResRoundTrip.textSeg_typeDeclR tn ps rs htn

/-- Production `Render.field` prints the declaration as `typeDeclRText`. -/
theorem render_typeDeclR (tn : String) (ps rs : List SType) :
    Render.field (typeDeclRTarget tn ps rs).desc = .ok (typeDeclRText tn ps rs) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FuncTypeResRoundTrip.render_typeDeclR tn ps rs

/-- **The round-trip contract of a declaration with any number of results.** -/
theorem fieldRT_typeDeclR (tn : String) (ps rs : List SType) (htn : IdentOk tn ' ' = true) :
    FieldRT (typeDeclRSeg tn ps rs) (typeDeclRText tn ps rs) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FuncTypeResRoundTrip.fieldRT_typeDeclR tn ps rs htn

/-- **Declarations with any number of results, mixed with every earlier round-trip field.** -/
theorem parseString_render_mixedDeclR (rts : List (FieldSeg × String))
    (h : ∀ p ∈ rts, (∃ m f t, IdentOk f ':' = true ∧ IdentOk t ';' = true ∧
        p = (fnImportSeg m f t, fnImportText m f t)) ∨
      (∃ m isMut g T, IdentOk g ':' = true ∧
        p = (globalImportSeg m isMut g T, globalImportText m isMut g T)) ∨
      (∃ isMut g b, IdentOk g ':' = true ∧
        p = (i32GlobalSeg isMut g b, i32GlobalText isMut g b)) ∨
      (∃ isMut g b, IdentOk g ':' = true ∧
        p = (i64GlobalSeg isMut g b, i64GlobalText isMut g b)) ∨
      (∃ i name b, p = (constFnSeg i name b, fnFieldText i (Literal.intSpelling b) name)) ∨
      p = (typeI32Seg, typeI32Text) ∨
      (∃ tn ps R, IdentOk tn ' ' = true ∧ p = (typeDeclSeg tn ps R, typeDeclText tn ps R)) ∨
      (∃ tn ps rs, IdentOk tn ' ' = true ∧
        p = (typeDeclRSeg tn ps rs, typeDeclRText tn ps rs))) :
    ∃ s p, Render.render (rts.map (fun p => p.1.target)) = .ok s ∧ parseString s = .ok p ∧
      relocModule Loc.dummy p = rts.map (fun p => p.1.target) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FuncTypeResRoundTrip.parseString_render_mixedDeclR rts
    (fun p hp => by
      rcases h p hp with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
      · exact .inl (.inl (.inl (.inl (.inl (.inl h1)))))
      · exact .inl (.inl (.inl (.inl (.inl (.inr (.inl h2))))))
      · exact .inl (.inl (.inl (.inl (.inl (.inr (.inr h3))))))
      · exact .inl (.inl (.inl (.inl (.inr h4))))
      · exact .inl (.inl (.inl (.inr h5)))
      · exact .inl (.inl (.inr h6))
      · exact .inl (.inr h7)
      · exact .inr h8)

end Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeResRoundTrip
