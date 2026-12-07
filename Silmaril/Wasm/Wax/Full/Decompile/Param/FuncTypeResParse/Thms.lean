module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeResParse.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamFuncTypeResParse

/-! # Function-type declarations with zero, one or several results: token-level parser

This generalizes #9449's one-result `fieldCursor_typeDecl`, which is unchanged, to any number of
numeric results. The result syntax follows production `Parse.funcType` / `Parse.resultType` and
production `Render.funcType` / `Render.resultType`:
* no result: no arrow;
* one result: `-> R`;
* `m ≥ 2` results: `-> (R₁, …, Rₘ)`.

* `resultType_paren` (proof module `frun_resultType_paren`): production `resultType` reads
  `( R₁ , … , Rₘ )`, `m ≥ 1`, followed by anything, to `[R₁, …, Rₘ]`. This is the reusable
  lemma; it walks production's own loop, including its `,`-then-`)` early exit.
* `funcType_res`: production `funcType` reads `(T₁, …, Tₖ) <results>` before `;`, with any `k`
  unnamed parameters and any number of results.
* `fieldCursor_typeDeclR`, `typeDeclRSeg_ok`: production `moduleField` reads
  `type tn = fn(T₁, …, Tₖ) <results>;` at any offset, at fuel `≥ 1`, to `typeDeclRTarget`.

**Bounds.**
* Token level only; the rendered text and its lexing are a separate step.
* Parameters and results are numeric `SType`s; parameters are unnamed.
* The trailing-comma form `-> (R₁, …, Rₘ,)` and the empty list `-> ()` are accepted by production
  but not printed by the renderer, and are not covered.
* No `rec`, supertypes or descriptors.

No production change.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeResParse

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeParse

/-- Parenthesized results `( R₁ , … , Rₘ )`, `m ≥ 1`, read by production `resultType`. -/
theorem resultType_paren {ts : Array LToken} {i : Nat} {rs : List SType} {r : List Token}
    (hne : rs ≠ []) (h : (KL ts).drop i = .lparen :: (tyListToks rs ++ .rparen :: r)) :
    frun (Parse.resultType ts) i = .ok (rs.map SType.full, i + 1 + (tyListToks rs).length + 1) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FuncTypeResParse.frun_resultType_paren hne h

/-- `funcType` with unnamed numeric parameters and zero, one or several numeric results. -/
theorem funcType_res {ts : Array LToken} {i : Nat} {ps rs : List SType} {r : List Token}
    (h : (KL ts).drop i = .lparen :: (tyListToks ps ++ .rparen :: (resListToks rs ++ .semi :: r))) :
    ∃ ft, frun (Parse.funcType ts) i =
        .ok (ft, i + 1 + (tyListToks ps).length + 1 + (resListToks rs).length) ∧
      ft.params.map pview = ps.map (fun T => (none, T.full)) ∧ ft.results = rs.map SType.full :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FuncTypeResParse.frun_funcType_res h

/-- **The declaration with any number of results is a field cursor.** -/
theorem fieldCursor_typeDeclR (tn : String) (ps rs : List SType) :
    FieldCursor (typeDeclRToks tn ps rs) 1 (typeDeclRTarget tn ps rs) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FuncTypeResParse.fieldCursor_typeDeclR tn ps rs

/-- The declaration is an `Ok` field segment. -/
theorem typeDeclRSeg_ok (tn : String) (ps rs : List SType) : (typeDeclRSeg tn ps rs).Ok :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FuncTypeResParse.typeDeclRSeg_ok tn ps rs

end Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeResParse
