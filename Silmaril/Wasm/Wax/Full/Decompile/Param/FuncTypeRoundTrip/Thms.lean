module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeRoundTrip.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.TypeRoundTrip.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeParse.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamFuncTypeRoundTrip

/-! # Named function-type declarations in the end-to-end source round trip

The text-level companion of `FuncTypeParse` (#9449), which works at the **token** level. This topic
adds the **text** level: the characters production `Render.field` prints, and their lexing. It
generalizes #9446's fixed `type t_0 = fn() -> i32;` field, whose API is unchanged, to
`type tn = fn(T₁, …, Tₖ) -> R;`.

* `seg_tyList` (proof module): the reusable lexer lemma. The rendered type list
  `T₁, …, Tₖ` (`tyListText`, joined by `", "`), followed by `)`, is one lexer run to
  `tyListToks`, for any `k` and any `SType`s.
* `textSeg_typeDecl`: the whole rendered declaration line is a context-free `TextSeg` to
  `typeDeclToks`, at any offset and with any suffix.
* `render_typeDecl`: production `Render.field` prints `typeDeclTarget tn ps R` as `typeDeclText`.
* `fieldRT_typeDecl`: the full `FieldRT` contract.
* `parseString_render_mixedDecl`: any interleaving of these declarations with every earlier
  round-trip field round-trips through production render and `parseString`, up to locations.
  The earlier fields are function and global imports, `i32`/`i64` constant globals, exported
  constant functions and the fixed `t_0` type.

**Bounds.**
* The type name `tn` satisfies `IdentOk tn ' '`, the decidable one-token identifier condition
  for its follower, a space.
* Parameters are unnamed `SType`s (`i32`, `i64`, `f32`, `f64`), any number `k ≥ 0`, with
  exactly one `SType` result.
* Text is ASCII.
* Not covered: named parameters, result lists, no-result types, `rec`, supertypes and
  descriptors.

Structural only. No production change.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeRoundTrip

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip
open Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.ImportFieldParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalRoundTrip
open Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalI64RoundTrip
open Silmaril.Wasm.Wax.Full.Decompile.Param.TypeRoundTrip

/-- The rendered declaration line is a context-free lexer segment. -/
theorem textSeg_typeDecl (tn : String) (ps : List SType) (R : SType)
    (htn : IdentOk tn ' ' = true) : TextSeg (typeDeclText tn ps R) (typeDeclToks tn ps R) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FuncTypeRoundTrip.textSeg_typeDecl tn ps R htn

/-- Production `Render.field` prints the declaration as `typeDeclText`. -/
theorem render_typeDecl (tn : String) (ps : List SType) (R : SType) :
    Render.field (typeDeclTarget tn ps R).desc = .ok (typeDeclText tn ps R) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FuncTypeRoundTrip.render_typeDecl tn ps R

/-- **The round-trip contract of `type tn = fn(T₁, …, Tₖ) -> R;`.** -/
theorem fieldRT_typeDecl (tn : String) (ps : List SType) (R : SType)
    (htn : IdentOk tn ' ' = true) : FieldRT (typeDeclSeg tn ps R) (typeDeclText tn ps R) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FuncTypeRoundTrip.fieldRT_typeDecl tn ps R htn

/-- **Type declarations mixed with every earlier round-trip field.** -/
theorem parseString_render_mixedDecl (rts : List (FieldSeg × String))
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
      (∃ tn ps R, IdentOk tn ' ' = true ∧ p = (typeDeclSeg tn ps R, typeDeclText tn ps R))) :
    ∃ s p, Render.render (rts.map (fun p => p.1.target)) = .ok s ∧ parseString s = .ok p ∧
      relocModule Loc.dummy p = rts.map (fun p => p.1.target) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FuncTypeRoundTrip.parseString_render_mixedDecl rts
    (fun p hp => by
      rcases h p hp with h1 | h2 | h3 | h4 | h5 | h6 | h7
      · exact .inl (.inl (.inl (.inl (.inl h1))))
      · exact .inl (.inl (.inl (.inl (.inr (.inl h2)))))
      · exact .inl (.inl (.inl (.inl (.inr (.inr h3)))))
      · exact .inl (.inl (.inl (.inr h4)))
      · exact .inl (.inl (.inr h5))
      · exact .inl (.inr h6)
      · exact .inr h7)

end Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeRoundTrip
