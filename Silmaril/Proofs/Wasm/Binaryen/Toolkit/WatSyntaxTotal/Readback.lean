module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Readback
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxSound
public import Silmaril.Wasm.Binaryen.Toolkit.WatRender
public import Silmaril.Wasm.Binaryen.Toolkit.WatRenderComplete
public import Silmaril.Wasm.Binaryen.Toolkit.WatSource
public import Silmaril.Formats.SExp.EncodingWatFullLexer
public import Silmaril.Formats.SExp.WatRender.Thms
public import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatRenderComplete
public import Silmaril.Wasm.Text.Core.Modules
public import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Module

@[expose] public section

/-! # Read-back of canonical Core WAT through the executable text path -/

namespace Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal

open Silmaril Silmaril.Wasm Silmaril.Wasm.Text
open Silmaril.Wasm.Binaryen.Toolkit
open Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
open Silmaril.Formats.SExpEncoding Silmaril.Formats.SExpEncoding.Wat
open Silmaril.Formats.SExpPrinter
open Silmaril.Formats.SExpEncoding.Wat.Render
open Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatRender

/-- The profile is sufficient for the canonical renderer and its executable lexical check. -/
theorem renderModule_exec_total {m : Wasm.Module} (h : WatProfile m) :
    ∃ x text, moduleSyntax? m = some x ∧ renderWatDocument? x = some text ∧
      sexpWatFullExec? .core3 text = some x := by
  obtain ⟨x, hx, hd⟩ :=
    Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.moduleSyntax?_out h
  obtain ⟨trees, rfl, hp⟩ := hd
  let text := String.intercalate "\n" (trees.map (printSExp2With watAtomText))
  have hr : renderWatDocumentWith? watAtomText (doc trees) = some text := by
    exact renderWatDocumentWith?_watAtomText_eq hp
  have he : sexpWatExec? .core3 text = some (doc trees) := by
    exact sexpWatExec?_printDoc watAtomText trees (fun x hx =>
      printable (hp x hx))
  have hfull : sexpWatFullExec? .core3 text = some (doc trees) :=
    sexpWatFullExec?_of_bytes (sexpWatByteExec?_of_original he)
  exact ⟨doc trees, text, hx, renderWatDocument?_of_original hr, hfull⟩

/-- Any successful executable read-back of a canonical rendering denotes the source module. -/
theorem canonicalReadback?_eq {m m' : Wasm.Module}
    (hr : canonicalReadback? m = some m') : m' = m := by
  unfold canonicalReadback? at hr
  cases hs : moduleSyntax? m with
  | none => simp [hs] at hr
  | some tree =>
    cases ht : renderWatDocument? tree with
    | none => simp [hs, ht] at hr
    | some text =>
      cases hp : sexpWatFullExec? .core3 text with
      | none => simp [hs, ht, hp] at hr
      | some parsed =>
        cases hm : Wat.parseSupported? parsed with
        | none => simp [hs, ht, hp, hm] at hr
        | some read =>
          have hmr : read = m' := by simpa [hs, ht, hp, hm] using hr
          have hsource : Text.Core.Encodes text m :=
            ⟨tree, renderWatDocument?_sound ht, moduleSyntax?_sound hs⟩
          have hread : Text.Core.Encodes text read :=
            ⟨parsed, sexpWat_of_fullExec hp, Wat.parseSupported?_sound hm⟩
          exact hmr ▸ Text.Core.encodes_functional hread hsource

end Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal
