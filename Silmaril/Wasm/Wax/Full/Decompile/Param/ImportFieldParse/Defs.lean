module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse.Defs

/-! # Single-import field segments

These are the two import shapes the production renderer prints (`Render.importDecl`), as
`FieldSeqParse` segments:
* the function import `import "m" fn f: t;`: a type use, no inline signature, not exact, no
  attributes;
* the global import `import "m" let|const g: T;` with a numeric `T`.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.ImportFieldParse

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse

/-- The tokens of `import "m" fn f: t;`. -/
def fnImportToks (m : List UInt8) (f t : String) : List Token :=
  [.import_, .string m, .fn, .ident f, .colon, .ident t, .semi]

/-- The function import field, at `Loc.dummy`. -/
def fnImportTarget (m : List UInt8) (f t : String) : Located (ModuleField Loc) :=
  ⟨.import_ ⟨m, Loc.dummy⟩
    ⟨ImportDecl.mk ⟨f, Loc.dummy⟩ (.func (some ⟨t, Loc.dummy⟩) none false) [], Loc.dummy⟩,
    Loc.dummy⟩

/-- The function import as a field segment. -/
def fnImportSeg (m : List UInt8) (f t : String) : FieldSeg :=
  ⟨fnImportToks m f t, 3, fnImportTarget m f t⟩

/-- The tokens of `import "m" let|const g: T;`. -/
def globalImportToks (m : List UInt8) (isMut : Bool) (g : String) (T : SType) : List Token :=
  [.import_, .string m, mutTok isMut, .ident g, .colon, .ident T.name, .semi]

/-- The global import field, at `Loc.dummy`. -/
def globalImportTarget (m : List UInt8) (isMut : Bool) (g : String) (T : SType) :
    Located (ModuleField Loc) :=
  ⟨.import_ ⟨m, Loc.dummy⟩ ⟨ImportDecl.mk ⟨g, Loc.dummy⟩ (.global isMut T.full) [], Loc.dummy⟩,
    Loc.dummy⟩

/-- The global import as a field segment. -/
def globalImportSeg (m : List UInt8) (isMut : Bool) (g : String) (T : SType) : FieldSeg :=
  ⟨globalImportToks m isMut g T, 3, globalImportTarget m isMut g T⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param.ImportFieldParse
