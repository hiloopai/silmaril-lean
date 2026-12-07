module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeParse.Defs

/-! # Function-type declarations with zero, one or several results

The result side of `type tn = fn(T₁, …, Tₖ) -> …;`, as production `Parse.funcType` /
`Parse.resultType` read it and production `Render.funcType` / `Render.resultType` print it:
* no result: no arrow at all, so the declaration is `fn(…)`;
* one result `R`: `-> R`;
* two or more results `R₁, …, Rₘ`: `-> (R₁, …, Rₘ)`.

`FuncTypeParse` (#9449) is the one-result case; its definitions are unchanged.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeResParse

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeParse

/-- The result tokens: nothing, `-> R`, or `-> ( R₁ , … , Rₘ )`. -/
def resListToks : List SType → List Token
  | [] => []
  | [R] => [.arrow, .ident R.name]
  | R :: S :: rest => [.arrow, .lparen] ++ tyListToks (R :: S :: rest) ++ [.rparen]

/-- The tokens of `type tn = fn(T₁, …, Tₖ) <results>;`. -/
def typeDeclRToks (tn : String) (ps rs : List SType) : List Token :=
  [.type_, .ident tn, .equal, .fn, .lparen] ++ tyListToks ps ++ [.rparen] ++ resListToks rs ++
    [.semi]

/-- The function type with unnamed parameters `ps` and results `rs`, at `Loc.dummy`. -/
def funcTypeR (ps rs : List SType) : FuncType :=
  ⟨ps.map fun T => ⟨(none, T.full), Loc.dummy⟩, rs.map SType.full⟩

/-- The declaration field, at `Loc.dummy`. -/
def typeDeclRTarget (tn : String) (ps rs : List SType) : Located (ModuleField Loc) :=
  ⟨.type_ [⟨(⟨tn, Loc.dummy⟩, ⟨.func (funcTypeR ps rs), none, true, none, none⟩), Loc.dummy⟩],
    Loc.dummy⟩

/-- The declaration as a field segment, fuel offset `1`. -/
def typeDeclRSeg (tn : String) (ps rs : List SType) : FieldSeg :=
  ⟨typeDeclRToks tn ps rs, 1, typeDeclRTarget tn ps rs⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeResParse
