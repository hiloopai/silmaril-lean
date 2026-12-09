module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.ImportFieldParse.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamImportFieldParse

/-! # Single-import field cursors

These are the two import shapes the production renderer prints (`Render.importDecl`), as
`FieldSeqParse` cursors:

* `fieldCursor_fnImport`: `import "m" fn f: t;`. Production `moduleField`, at any fuel `k + 3`,
  reads it to `ModuleField.import_ m { id := f, kind := .func (some t) none false,
  attributes := [] }`, up to locations. The inline-signature `declSign` branch is not taken,
  since a type use is present.
* `fieldCursor_globalImport`: `import "m" let|const g: T;` with numeric `T`. It reads to
  `.import_ m { id := g, kind := .global isMut T, attributes := [] }`.
* `fnImportSeg_ok`, `globalImportSeg_ok`: both are `FieldSeg.Ok`.
* `parseTokens_mixed`: any interleaving of function imports, global imports, `f64` globals and
  exported constant `i32` functions parses with production `parseTokens`, up to locations.

**Scope.** Not covered:
* grouped imports `import "m" { … }`, which the renderer does not emit;
* inline-signature or exact (`!`) function imports, and `tag`, `memory` and `table` imports;
* attributes on imports;
* the lexer step.

There is no restriction on the module name bytes `m` or on the identifiers. No production change.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.ImportFieldParse

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse

/-- `import "m" fn f: t;` is a field cursor. -/
theorem fieldCursor_fnImport (m : List UInt8) (f t : String) :
    FieldCursor (fnImportToks m f t) 3 (fnImportTarget m f t) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ImportFieldParse.fieldCursor_fnImport m f t

/-- `import "m" let|const g: T;` is a field cursor. -/
theorem fieldCursor_globalImport (m : List UInt8) (isMut : Bool) (g : String) (T : SType) :
    FieldCursor (globalImportToks m isMut g T) 3 (globalImportTarget m isMut g T) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ImportFieldParse.fieldCursor_globalImport m isMut g T

/-- The function import is an `Ok` segment. -/
theorem fnImportSeg_ok (m : List UInt8) (f t : String) : (fnImportSeg m f t).Ok :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ImportFieldParse.fnImportSeg_ok m f t

/-- The global import is an `Ok` segment. -/
theorem globalImportSeg_ok (m : List UInt8) (isMut : Bool) (g : String) (T : SType) :
    (globalImportSeg m isMut g T).Ok :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ImportFieldParse.globalImportSeg_ok m isMut g T

/-- **A mixed module** of imports, globals and functions. -/
theorem parseTokens_mixed {ts : Array LToken} {segs : List FieldSeg}
    (hs : ∀ s ∈ segs, (∃ m f t, s = fnImportSeg m f t) ∨
      (∃ m isMut g T, s = globalImportSeg m isMut g T) ∨
      (∃ isMut x neg mag, s = f64GlobalSeg isMut x neg mag) ∨
      (∃ i name b, s = constFnSeg i name b))
    (h : KL ts = segsToks segs ++ [.eof]) :
    ∃ p, parseTokens ts = .ok p ∧ relocModule Loc.dummy p = segs.map FieldSeg.target :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ImportFieldParse.parseTokens_mixed hs h

/-- Lift any single (non-braced) import item through its module-name prefix. -/
theorem moduleField_import {ts : Array LToken} {i k : Nat} {m : List UInt8} {u v : Token}
    {r : List Token} {d : ImportDecl} {w : Nat}
    (h : (KL ts).drop i = .import_ :: .string m :: u :: v :: r) (hu : u ≠ .lbrace)
    {sp : Loc}
    (hd : frun (Parse.importItem ts (k + 1 + 1)) (i + 1 + 1) = .ok (⟨d, sp⟩, i + 1 + 1 + w)) :
    ∃ lm sp', frun (Parse.moduleField ts (k + 3)) i =
      .ok (.plain ⟨.import_ ⟨m, lm⟩ ⟨d, sp⟩, sp'⟩, i + 1 + 1 + w) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ImportFieldParse.moduleField_import h hu hd

end Silmaril.Wasm.Wax.Full.Decompile.Param.ImportFieldParse
