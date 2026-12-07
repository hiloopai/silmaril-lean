module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeResParse.Defs

/-! # Function-type declarations with named or unnamed numeric parameters

A parameter is `x: T` (named) or `T` (unnamed), freely mixed, as production `Parse.funcParam`
reads it and production `Render.funcType` prints it. Results are as in `FuncTypeResParse`.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeParamsParse

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeResParse

/-- A parameter: an optional name and a numeric type. -/
abbrev PItem := Option String × SType

/-- The tokens of one parameter: `x : T` or `T`. -/
def pItemToks : PItem → List Token
  | (some x, T) => [.ident x, .colon, .ident T.name]
  | (none, T) => [.ident T.name]

/-- The comma-separated parameter tokens. -/
def pListToks : List PItem → List Token
  | [] => []
  | [p] => pItemToks p
  | p :: q :: rest => pItemToks p ++ .comma :: pListToks (q :: rest)

/-- The tokens of `type tn = fn(p₁, …, pₖ) <results>;`. -/
def typeDeclPToks (tn : String) (ps : List PItem) (rs : List SType) : List Token :=
  [.type_, .ident tn, .equal, .fn, .lparen] ++ pListToks ps ++ [.rparen] ++ resListToks rs ++
    [.semi]

/-- One parameter, at `Loc.dummy`. -/
def pItemLoc : PItem → Located (Option Ident × ValType)
  | (x, T) => ⟨(x.map fun s => ⟨s, Loc.dummy⟩, T.full), Loc.dummy⟩

/-- The function type, at `Loc.dummy`. -/
def funcTypeP (ps : List PItem) (rs : List SType) : FuncType :=
  ⟨ps.map pItemLoc, rs.map SType.full⟩

/-- The declaration field, at `Loc.dummy`. -/
def typeDeclPTarget (tn : String) (ps : List PItem) (rs : List SType) :
    Located (ModuleField Loc) :=
  ⟨.type_ [⟨(⟨tn, Loc.dummy⟩, ⟨.func (funcTypeP ps rs), none, true, none, none⟩), Loc.dummy⟩],
    Loc.dummy⟩

/-- The declaration as a field segment, fuel offset `1`. -/
def typeDeclPSeg (tn : String) (ps : List PItem) (rs : List SType) : FieldSeg :=
  ⟨typeDeclPToks tn ps rs, 1, typeDeclPTarget tn ps rs⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeParamsParse
