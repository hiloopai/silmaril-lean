module

public import Silmaril.Wasm.Binaryen.Toolkit.WatRenderPrintable
import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatRenderComplete

/-! # Completeness of the canonical WAT renderer's lexical check

On `WatPrintable` documents (`WatRenderPrintable.lean`), `renderWatDocumentWith? watAtomText`,
and therefore `renderWatDocument?`, returns the printed text: the run-time re-lexing check
always passes. By `renderWatDocument?_sound`, the text denotes the document under the Core 3.0
lexical grammar `sexpWat3`. The general argument, for any atom printer, is
`Formats.SExpEncoding.Wat.Render.sexpWatExec?_printDoc`.
-/

@[expose] public section

namespace Silmaril.Wasm.Binaryen.Toolkit

open Silmaril.Formats Silmaril.Formats.SExpEncoding Silmaril.Formats.SExpPrinter

/-- The rendered text of a printable document: its trees, printed, joined by newlines. -/
theorem renderWatDocumentWith?_watAtomText_eq {trees : List SExp}
    (h : ∀ x ∈ trees, WatPrintable x) :
    renderWatDocumentWith? watAtomText (doc trees) =
      some (String.intercalate "\n" (trees.map (printSExp2With watAtomText))) :=
  Proofs.Wasm.Binaryen.Toolkit.WatRender.render_complete h

theorem renderWatDocumentWith?_watAtomText_complete {tree : SExp} (h : WatDocument tree) :
    ∃ text, renderWatDocumentWith? watAtomText tree = some text := by
  obtain ⟨trees, rfl, h⟩ := h
  exact ⟨_, renderWatDocumentWith?_watAtomText_eq h⟩

/-- **The canonical renderer succeeds on printable documents**, with text denoting them. -/
theorem renderWatDocument?_complete {tree : SExp} (h : WatDocument tree) :
    ∃ text, renderWatDocument? tree = some text ∧ Wat.sexpWat3 text tree := by
  obtain ⟨text, ht⟩ := renderWatDocumentWith?_watAtomText_complete h
  exact ⟨text, renderWatDocument?_of_original ht,
    renderWatDocument?_sound (renderWatDocument?_of_original ht)⟩

end Silmaril.Wasm.Binaryen.Toolkit
