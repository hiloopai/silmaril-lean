module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeParamsParse.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeResParse.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamFuncTypeParamsParse

/-! # Function-type declarations with named or unnamed numeric parameters: token-level parser

This generalizes #9460's unnamed-parameter cursor (`FuncTypeResParse`, unchanged). Each parameter
is now `x: T` (named) or `T` (unnamed), freely mixed, as production `Parse.funcParam` reads it
(an `IDENT` followed by `:` starts a named parameter). Results are zero, one or several numeric
types (`resListToks`).

* `funcParam_item` (proof module `frun_funcParam_item`): one parameter before `,` or `)`. A named
  parameter reuses the fragment lane's `frun_funcParam`, an unnamed one #9449's
  `frun_funcParam_unnamed`.
* `funcType_p`: production `funcType` reads `(p₁, …, pₖ) <results>` before `;`. The parameters
  view as `(name?, Tᵢ)`.
* `fieldCursor_typeDeclP`, `typeDeclPSeg_ok`: production `moduleField` reads
  `type tn = fn(p₁, …, pₖ) <results>;` at any offset, at fuel `≥ 1`, relocating to
  `typeDeclPTarget`.

**Bounds.**
* Token level only; the text-level `FieldRT` is separate.
* Parameter names are any `IDENT` token here (lexing constraints belong to the text level).
* Types are numeric `SType`s.
* No `rec`, supertypes, descriptors, or the parse-only `-> ()` / trailing-comma spellings.

No production change.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeParamsParse

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeResParse

/-- `funcType` with named or unnamed numeric parameters and any number of numeric results. -/
theorem funcType_p {ts : Array LToken} {i : Nat} {ps : List PItem} {rs : List SType}
    {r : List Token}
    (h : (KL ts).drop i = .lparen :: (pListToks ps ++ .rparen :: (resListToks rs ++ .semi :: r))) :
    ∃ ft, frun (Parse.funcType ts) i =
        .ok (ft, i + 1 + (pListToks ps).length + 1 + (resListToks rs).length) ∧
      ft.params.map pview = ps.map (fun p => (p.1, p.2.full)) ∧ ft.results = rs.map SType.full :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FuncTypeParamsParse.frun_funcType_p h

/-- **The declaration with named or unnamed parameters is a field cursor.** -/
theorem fieldCursor_typeDeclP (tn : String) (ps : List PItem) (rs : List SType) :
    FieldCursor (typeDeclPToks tn ps rs) 1 (typeDeclPTarget tn ps rs) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FuncTypeParamsParse.fieldCursor_typeDeclP tn ps rs

/-- The declaration is an `Ok` field segment. -/
theorem typeDeclPSeg_ok (tn : String) (ps : List PItem) (rs : List SType) :
    (typeDeclPSeg tn ps rs).Ok :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FuncTypeParamsParse.typeDeclPSeg_ok tn ps rs

end Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeParamsParse
