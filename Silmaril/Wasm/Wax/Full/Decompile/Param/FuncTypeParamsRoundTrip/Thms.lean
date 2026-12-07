module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeParamsRoundTrip.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeParamsParse.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeResRoundTrip.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamFuncTypeParamsRoundTrip

/-! # Declarations with named or unnamed parameters: text level

The text-level companion of `FuncTypeParamsParse` (#9469), which works at the token level. This
topic covers what production `Render.field` prints for `typeDeclPTarget tn ps rs` and how that
text lexes. Parameters are named or unnamed and freely mixed (`x: T` / `T`); results are as in
`FuncTypeResRoundTrip` (#9464), whose API is unchanged.

**Lexical spelling conditions.**
* The type name satisfies `IdentOk tn ' '`.
* Every parameter name satisfies `IdentOk x ':'` (`NamesOk ps`): it lexes as one identifier when
  followed by its `:`.

Both are decidable and are explicit premises. They exclude keywords, names starting with a digit,
`n` or another non-plain scalar, and non-ASCII names.

* `seg_pItem` / `seg_pList` (proof module): the reusable lexer segments for one parameter
  (`x: T` or `T`) and for the `", "`-joined list before `)`.
* `textSeg_typeDeclP`: the whole line is a context-free `TextSeg` to `typeDeclPToks`.
* `render_typeDeclP`: production `Render.field` prints exactly `typeDeclPText`.
* `fieldRT_typeDeclP`: the full `FieldRT` contract.
* `parseString_render_mixedDeclP`: these declarations, mixed with every earlier round-trip field,
  round-trip through production render and `parseString`, up to locations. Since
  `parseString s` is `parseBytes s.toUTF8`, this is also the `parseBytes` statement.

Structural only. No production change.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeParamsRoundTrip

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip
open Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeResParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeParamsParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeRoundTrip
open Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeResRoundTrip
open Silmaril.Wasm.Wax.Full.Decompile.Param.ImportFieldParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalRoundTrip
open Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalI64RoundTrip
open Silmaril.Wasm.Wax.Full.Decompile.Param.TypeRoundTrip

/-- The rendered declaration line is a context-free lexer segment. -/
theorem textSeg_typeDeclP (tn : String) (ps : List PItem) (rs : List SType)
    (htn : IdentOk tn ' ' = true) (hn : NamesOk ps) :
    TextSeg (typeDeclPText tn ps rs) (typeDeclPToks tn ps rs) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FuncTypeParamsRoundTrip.textSeg_typeDeclP tn ps rs htn hn

/-- Production `Render.field` prints the declaration as `typeDeclPText`. -/
theorem render_typeDeclP (tn : String) (ps : List PItem) (rs : List SType) :
    Render.field (typeDeclPTarget tn ps rs).desc = .ok (typeDeclPText tn ps rs) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FuncTypeParamsRoundTrip.render_typeDeclP tn ps rs

/-- **The round-trip contract of a declaration with named or unnamed parameters.** -/
theorem fieldRT_typeDeclP (tn : String) (ps : List PItem) (rs : List SType)
    (htn : IdentOk tn ' ' = true) (hn : NamesOk ps) :
    FieldRT (typeDeclPSeg tn ps rs) (typeDeclPText tn ps rs) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FuncTypeParamsRoundTrip.fieldRT_typeDeclP tn ps rs htn hn

/-- **Declarations with named or unnamed parameters, mixed with every earlier round-trip
field.** -/
theorem parseString_render_mixedDeclP (rts : List (FieldSeg × String))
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
        p = (typeDeclRSeg tn ps rs, typeDeclRText tn ps rs)) ∨
      (∃ tn ps rs, IdentOk tn ' ' = true ∧ NamesOk ps ∧
        p = (typeDeclPSeg tn ps rs, typeDeclPText tn ps rs))) :
    ∃ s p, Render.render (rts.map (fun p => p.1.target)) = .ok s ∧ parseString s = .ok p ∧
      relocModule Loc.dummy p = rts.map (fun p => p.1.target) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FuncTypeParamsRoundTrip.parseString_render_mixedDeclP rts
    (fun p hp => by
      rcases h p hp with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9
      · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl h1))))))
      · exact .inl (.inl (.inl (.inl (.inl (.inl (.inr (.inl h2)))))))
      · exact .inl (.inl (.inl (.inl (.inl (.inl (.inr (.inr h3)))))))
      · exact .inl (.inl (.inl (.inl (.inl (.inr h4)))))
      · exact .inl (.inl (.inl (.inl (.inr h5))))
      · exact .inl (.inl (.inl (.inr h6)))
      · exact .inl (.inl (.inr h7))
      · exact .inl (.inr h8)
      · exact .inr h9)

end Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeParamsRoundTrip
