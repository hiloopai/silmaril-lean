module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalI64RoundTrip.Defs

/-! # Global definitions without an explicit type, as field segments

`let|const x = e;`: the production parser's `definition` treats `: valtype` as optional, and the
production renderer omits it when the field's type is `none`. These are the token window, the
target field and the field segment, with the decompiler's `i32` and `i64` literal instances.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.UntypedGlobalParse

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse

/-- The token kinds of `let|const x = e;`. -/
def untypedGlobalToks (isMut : Bool) (x : String) (etoks : List Token) : List Token :=
  [mutTok isMut, .ident x, .equal] ++ etoks ++ [.semi]

/-- The untyped global definition field, at `Loc.dummy`, with no attributes. -/
def untypedGlobalTarget (isMut : Bool) (x : String) (e : Instr Loc) :
    Located (ModuleField Loc) :=
  ⟨.global ⟨x, Loc.dummy⟩ isMut none e [], Loc.dummy⟩

/-- The untyped global as a field segment, with the expression's fuel offset `ce`. -/
def untypedGlobalSeg (isMut : Bool) (x : String) (etoks : List Token) (ce : Nat)
    (e : Instr Loc) : FieldSeg :=
  ⟨untypedGlobalToks isMut x etoks, ce + 2, untypedGlobalTarget isMut x e⟩

/-- `let|const x = <lit>;` with the decompiler's `i32` literal `litWax .i32 b`. -/
def untypedI32GlobalSeg (isMut : Bool) (x : String) (b : BitVec 32) : FieldSeg :=
  untypedGlobalSeg isMut x (signedKinds b) 4 (litWax .i32 b)

/-- `let|const x = (<lit> : i64);` with the decompiler's `i64` literal `litWax .i64 b`. -/
def untypedI64GlobalSeg (isMut : Bool) (x : String) (b : BitVec 64) : FieldSeg :=
  untypedGlobalSeg isMut x (leafKinds .i64 2 b) 6 (litWax .i64 b)

end Silmaril.Wasm.Wax.Full.Decompile.Param.UntypedGlobalParse
