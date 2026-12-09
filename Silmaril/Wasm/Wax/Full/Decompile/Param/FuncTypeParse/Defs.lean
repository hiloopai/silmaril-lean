module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse.Defs

/-! # Named function-type declarations as field segments

`type tn = fn(T₁, …, Tₖ) -> R;` with unnamed numeric parameters `Tᵢ` and one numeric result `R`
(`SType`: `i32`, `i64`, `f32`, `f64`): its token kinds, the field it parses to (at `Loc.dummy`),
and its field segment.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeParse

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse

/-- The comma-separated type names `T₁, …, Tₖ`. -/
def tyListToks : List SType → List Token
  | [] => []
  | [T] => [.ident T.name]
  | T :: U :: rest => .ident T.name :: .comma :: tyListToks (U :: rest)

/-- The tokens of `type tn = fn(T₁, …, Tₖ) -> R;`. -/
def typeDeclToks (tn : String) (ps : List SType) (R : SType) : List Token :=
  [.type_, .ident tn, .equal, .fn, .lparen] ++ tyListToks ps ++
    [.rparen, .arrow, .ident R.name, .semi]

/-- The function type `(T₁, …, Tₖ) -> R`, unnamed parameters, at `Loc.dummy`. -/
def funcTypeOf (ps : List SType) (R : SType) : FuncType :=
  ⟨ps.map fun T => ⟨(none, T.full), Loc.dummy⟩, [R.full]⟩

/-- The declaration field, at `Loc.dummy`. -/
def typeDeclTarget (tn : String) (ps : List SType) (R : SType) : Located (ModuleField Loc) :=
  ⟨.type_ [⟨(⟨tn, Loc.dummy⟩, ⟨.func (funcTypeOf ps R), none, true, none, none⟩), Loc.dummy⟩],
    Loc.dummy⟩

/-- The declaration as a field segment, fuel offset `1`. -/
def typeDeclSeg (tn : String) (ps : List SType) (R : SType) : FieldSeg :=
  ⟨typeDeclToks tn ps R, 1, typeDeclTarget tn ps R⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeParse
