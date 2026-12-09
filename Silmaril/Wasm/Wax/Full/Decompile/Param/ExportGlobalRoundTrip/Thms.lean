module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.ExportGlobalRoundTrip.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.ExportGlobalParse.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalRoundTrip.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamExportGlobalRoundTrip

/-! # Exported `i32` constant globals in the end-to-end source round trip

The field is `#[export = "name"]` on its own line, then `let|const g: i32 = <lit>;`, with the
decompiler's `i32` literal for any `b` and any export name (escaped bytes included). #9411 gave the
token-level parser cursor; this topic adds the text level.

* `seg_exportLine` (proof module): the reusable lexer segment for the attribute line
  `#[export = "name"]` and its newline, for any export name. The string is
  `StringLit.step_stringLit`.
* `textSeg_exportI32Global`: the whole rendered field is a context-free `TextSeg`. It composes
  `seg_exportLine` with #9438's `textSeg_i32Global`.
* `render_exportI32Global`: production `Render.field` prints exactly `exportI32GlobalText`.
* `fieldRT_exportI32Global`: the full `FieldRT` contract. The parser side is #9411's
  `exportGlobalSeg_ok` with #9438's literal cursor.
* `parseString_render_mixedExp`: exported globals compose with **any** fields that have a
  `FieldRT` contract, e.g. every earlier `fieldRT_*`. The module round-trips through production
  render and `parseString` (= `parseBytes` on the UTF-8), up to locations.

**Bounds.**
* `IdentOk g ':'` for the global name.
* The attribute list is exactly one `export` attribute.
* `i32` type with a single literal initializer.
* ASCII text (the rendered string literal escapes every non-printable or non-ASCII byte).

Structural only. No production change.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.ExportGlobalRoundTrip

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip
open Silmaril.Wasm.Wax.Full.Decompile.Param.ExportGlobalParse

/-- The rendered exported global is a context-free lexer segment. -/
theorem textSeg_exportI32Global (name : String) (isMut : Bool) (g : String) (b : BitVec 32)
    (hg : IdentOk g ':' = true) :
    TextSeg (exportI32GlobalText name isMut g b)
      (exportGlobalToks name isMut g .i32 (signedKinds b)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ExportGlobalRoundTrip.textSeg_exportI32Global
    name isMut g b hg

/-- Production `Render.field` prints the exported global as `exportI32GlobalText`. -/
theorem render_exportI32Global (name : String) (isMut : Bool) (g : String) (b : BitVec 32) :
    Render.field (exportI32GlobalSeg name isMut g b).target.desc =
      .ok (exportI32GlobalText name isMut g b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ExportGlobalRoundTrip.render_exportI32Global
    name isMut g b

/-- **The round-trip contract of the exported `i32` constant global.** -/
theorem fieldRT_exportI32Global (name : String) (isMut : Bool) (g : String) (b : BitVec 32)
    (hg : IdentOk g ':' = true) :
    FieldRT (exportI32GlobalSeg name isMut g b) (exportI32GlobalText name isMut g b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ExportGlobalRoundTrip.fieldRT_exportI32Global
    name isMut g b hg

/-- **Exported globals mixed with any fields that have round-trip contracts.** -/
theorem parseString_render_mixedExp (rts : List (FieldSeg × String))
    (h : ∀ p ∈ rts, FieldRT p.1 p.2 ∨
      ∃ name isMut g b, IdentOk g ':' = true ∧
        p = (exportI32GlobalSeg name isMut g b, exportI32GlobalText name isMut g b)) :
    ∃ s p, Render.render (rts.map (fun p => p.1.target)) = .ok s ∧ parseString s = .ok p ∧
      relocModule Loc.dummy p = rts.map (fun p => p.1.target) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ExportGlobalRoundTrip.parseString_render_mixedExp rts h

end Silmaril.Wasm.Wax.Full.Decompile.Param.ExportGlobalRoundTrip
