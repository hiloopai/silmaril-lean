module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Convert.Defs

/-! # Exported global definitions as field segments

The renderer prints a global's attributes before it, so an exported global is
`#[export = "name"] let|const x: T = e;`. These are its tokens, target and segment for
`FieldSeqParse`.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.ExportGlobalParse

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse

/-- The tokens of `#[export = "name"]`. -/
def exportToks (name : String) : List Token :=
  [.sharp, .lbracket, .ident "export", .equal, .string name.toUTF8.toList, .rbracket]

/-- The tokens of `#[export = "name"] let|const x: T = e;`. -/
def exportGlobalToks (name : String) (isMut : Bool) (x : String) (T : SType)
    (etoks : List Token) : List Token :=
  exportToks name ++ globalToks isMut x T etoks

/-- The exported global field, at `Loc.dummy`. -/
def exportGlobalTarget (name : String) (isMut : Bool) (x : String) (T : SType) (e : Instr Loc) :
    Located (ModuleField Loc) :=
  ⟨.global ⟨x, Loc.dummy⟩ isMut (some T.full) e [Convert.stringAttr "export" name], Loc.dummy⟩

/-- The exported global as a field segment, with the expression's fuel offset `ce`. -/
def exportGlobalSeg (name : String) (isMut : Bool) (x : String) (T : SType) (etoks : List Token)
    (ce : Nat) (e : Instr Loc) : FieldSeg :=
  ⟨exportGlobalToks name isMut x T etoks, ce + 5, exportGlobalTarget name isMut x T e⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param.ExportGlobalParse
