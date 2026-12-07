module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.ExportGlobalI64RoundTrip.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.ExportGlobalRoundTrip.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalI64RoundTrip.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamExportGlobalI64RoundTrip

/-! # Exported `i64` constant globals in the end-to-end source round trip

The `i64` companion of `ExportGlobalRoundTrip` (#9482). The field is `#[export = "name"]` on its
own line, then `let|const g: i64 = (<lit> : i64);`. The literal is the decompiler's `litWax .i64 b`,
for every `b : BitVec 64`, and the export name is arbitrary (escaped bytes included).

**No new lexical, parser or render lemma.** The proofs only compose existing pieces:
* #9482's export-line segment `seg_exportLine`;
* #9442's `i64` line segment, literal cursor and render (`LexInt.render_litWax`);
* #9411's `exportGlobalSeg_ok`.

The results:
* `textSeg_exportI64Global`: the rendered field is a context-free `TextSeg`.
* `render_exportI64Global`: production `Render.field` prints exactly `exportI64GlobalText`.
* `fieldRT_exportI64Global`: the full `FieldRT` contract.
* `parseString_render_mixedExp64`: exported `i64` globals compose with **any** fields that have
  a `FieldRT` contract, e.g. `fieldRT_exportI32Global` and every earlier `fieldRT_*`. The module
  round-trips through production render and `parseString` (= `parseBytes` on the UTF-8), up to
  locations.

**Bounds.**
* `IdentOk g ':'` for the global name.
* The attribute list is exactly one `export` attribute.
* `i64` type with a single literal initializer.
* ASCII text.

Structural only. No production change.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.ExportGlobalI64RoundTrip

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip
open Silmaril.Wasm.Wax.Full.Decompile.Param.ExportGlobalParse

/-- The rendered exported `i64` global is a context-free lexer segment. -/
theorem textSeg_exportI64Global (name : String) (isMut : Bool) (g : String) (b : BitVec 64)
    (hg : IdentOk g ':' = true) :
    TextSeg (exportI64GlobalText name isMut g b)
      (exportGlobalToks name isMut g .i64 (leafKinds .i64 2 b)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ExportGlobalI64RoundTrip.textSeg_exportI64Global
    name isMut g b hg

/-- Production `Render.field` prints the exported `i64` global as `exportI64GlobalText`. -/
theorem render_exportI64Global (name : String) (isMut : Bool) (g : String) (b : BitVec 64) :
    Render.field (exportI64GlobalSeg name isMut g b).target.desc =
      .ok (exportI64GlobalText name isMut g b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ExportGlobalI64RoundTrip.render_exportI64Global
    name isMut g b

/-- **The round-trip contract of the exported `i64` constant global.** -/
theorem fieldRT_exportI64Global (name : String) (isMut : Bool) (g : String) (b : BitVec 64)
    (hg : IdentOk g ':' = true) :
    FieldRT (exportI64GlobalSeg name isMut g b) (exportI64GlobalText name isMut g b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ExportGlobalI64RoundTrip.fieldRT_exportI64Global
    name isMut g b hg

/-- **Exported `i64` globals mixed with any fields that have round-trip contracts.** -/
theorem parseString_render_mixedExp64 (rts : List (FieldSeg × String))
    (h : ∀ p ∈ rts, FieldRT p.1 p.2 ∨
      ∃ name isMut g b, IdentOk g ':' = true ∧
        p = (exportI64GlobalSeg name isMut g b, exportI64GlobalText name isMut g b)) :
    ∃ s p, Render.render (rts.map (fun p => p.1.target)) = .ok s ∧ parseString s = .ok p ∧
      relocModule Loc.dummy p = rts.map (fun p => p.1.target) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ExportGlobalI64RoundTrip.parseString_render_mixedExp64
    rts h

end Silmaril.Wasm.Wax.Full.Decompile.Param.ExportGlobalI64RoundTrip
