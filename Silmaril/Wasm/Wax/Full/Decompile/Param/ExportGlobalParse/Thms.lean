module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.ExportGlobalParse.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamExportGlobalParse

/-! # Exported global definitions as field cursors

The production renderer prints a global's attributes before it, so an exported global reads
`#[export = "name"] let|const x: T = e;`.

* `fieldCursor_exportGlobal`: this is a `FieldCursor` at fuel offset `ce + 5`, given an
  `ExprCursor` for `e` at offset `ce`. The read goes through production `moduleField`'s default
  branch, then `attrList` with one `export` attribute, then `definition` with non-empty
  attributes, whose location widens over them. It reads to
  `ModuleField.global x isMut (some T) e [Convert.stringAttr "export" name]`, up to locations.
* `exportGlobalSeg_ok`: hence it is `FieldSeg.Ok` when `ce ≤ 64 * |e's tokens|`.
  `exportF64GlobalSeg_ok` is the `f64` literal instance.

With `FieldSeqParse.parseTokens_fieldSeq`, exported globals mix with every other `Ok` segment.

**Scope.** Not covered:
* attribute lists other than a single `export`;
* untyped globals;
* the lexer step.

No production change. The attribute step is proved here from public interfaces
(`CTreeLeafParse.exprTail_stops_at`), not imported from another topic's proofs.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.ExportGlobalParse

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse

/-- `#[export = "name"] let|const x: T = e;` is a field cursor. -/
theorem fieldCursor_exportGlobal {name : String} {isMut : Bool} {x : String} {T : SType}
    {etoks : List Token} {ce : Nat} {et : Instr Loc} (he : ExprCursor etoks ce et) :
    FieldCursor (exportGlobalToks name isMut x T etoks) (ce + 5)
      (exportGlobalTarget name isMut x T et) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ExportGlobalParse.fieldCursor_exportGlobal he

/-- The exported global is an `Ok` segment. -/
theorem exportGlobalSeg_ok {name : String} {isMut : Bool} {x : String} {T : SType}
    {etoks : List Token} {ce : Nat} {et : Instr Loc} (he : ExprCursor etoks ce et)
    (hce : ce ≤ 64 * etoks.length) : (exportGlobalSeg name isMut x T etoks ce et).Ok :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ExportGlobalParse.exportGlobalSeg_ok he hce

/-- The exported `f64` literal global is an `Ok` segment. -/
theorem exportF64GlobalSeg_ok (name : String) (isMut : Bool) (x : String) (neg : Bool)
    (mag : String) :
    (exportGlobalSeg name isMut x .f64 (floatSignedKinds neg mag) 4 (signedFloat neg mag)).Ok :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ExportGlobalParse.exportF64GlobalSeg_ok name isMut x neg mag

/-- A string-valued attribute expression stops before the closing bracket. -/
theorem frun_expr_string {ts : Array LToken} {i n : Nat} {bs : List UInt8} {r : List Token}
    (h : (KL ts).drop i = .string bs :: .rbracket :: r) :
    ∃ l, frun (Parse.expr ts (n + 1 + 1) 0 false) i =
      .ok ((Parse.mkI (.string none bs) l, .plain), i + 1) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ExportGlobalParse.frun_expr_string h

end Silmaril.Wasm.Wax.Full.Decompile.Param.ExportGlobalParse
