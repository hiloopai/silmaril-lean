module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeParse.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamFuncTypeParse

/-! # Production parser cursor for named function-type declarations

The parser half of generalizing #9446's fixed `type t_0 = fn() -> i32;` round-trip field. The
declaration is `type tn = fn(T₁, …, Tₖ) -> R;`, with:
* any type name `tn` (any `IDENT` token);
* any number `k ≥ 0` of unnamed numeric parameters `Tᵢ : SType`;
* one numeric result `R : SType`.

* `frun_funcType_unnamed` (proof module): production `funcType` reads `(T₁, …, Tₖ) -> R`,
  followed by anything, to a function type whose parameters view as `(none, Tᵢ)` and whose
  results are `[R]`. This is the unnamed-parameter counterpart of the fragment lane's named
  `frun_funcType`, and the first missing reusable lemma for these declarations. It covers any `k`
  (`uparams_loop`), not only the fixed two-parameter `frun_funcType_two`.
* `fieldCursor_typeDecl`: production `moduleField`, at any fuel `k + 1`, reads the declaration
  exactly, after any prefix and before any suffix. The result relocates to `typeDeclTarget`.
* `typeDeclSeg_ok`: the declaration is an `Ok` field segment (`FieldSeqParse`), so it composes
  with every other field cursor in `parseTokens_fieldSeq`.

**Bounds.**
* Parameters are unnamed; named parameters `x: T` are already covered by the fragment lane's
  `frun_funcType`.
* Exactly one result; result lists `-> (…)` and no-result types are not covered.
* No `rec`, supertypes or descriptors.
* Fuel: `moduleField` needs fuel `≥ 1`.

The lexer and render halves (a `FieldRT`) are separate. No production change.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeParse

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse

/-- `funcType` over unnamed numeric parameters and one numeric result. -/
theorem funcType_unnamed {ts : Array LToken} {i : Nat} {ps : List SType} {R : SType}
    {r : List Token}
    (h : (KL ts).drop i = .lparen :: (tyListToks ps ++ .rparen :: .arrow :: .ident R.name :: r)) :
    ∃ ft, frun (Parse.funcType ts) i = .ok (ft, i + 1 + (tyListToks ps).length + 1 + 2) ∧
      ft.params.map pview = ps.map (fun T => (none, T.full)) ∧ ft.results = [R.full] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FuncTypeParse.frun_funcType_unnamed h

/-- **The declaration `type tn = fn(T₁, …, Tₖ) -> R;` is a field cursor.** -/
theorem fieldCursor_typeDecl (tn : String) (ps : List SType) (R : SType) :
    FieldCursor (typeDeclToks tn ps R) 1 (typeDeclTarget tn ps R) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FuncTypeParse.fieldCursor_typeDecl tn ps R

/-- The declaration is an `Ok` field segment. -/
theorem typeDeclSeg_ok (tn : String) (ps : List SType) (R : SType) : (typeDeclSeg tn ps R).Ok :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FuncTypeParse.typeDeclSeg_ok tn ps R

end Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeParse
