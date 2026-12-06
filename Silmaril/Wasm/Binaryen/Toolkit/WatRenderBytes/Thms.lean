module

public import Silmaril.Wasm.Binaryen.Toolkit.WatRenderBytes.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatRender
public import Silmaril.Formats.SExp.EncodingWatFullLexer
import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatRenderBytes

/-! # The canonical WAT renderer on byte strings: completeness and exact read-back

* **Exact decoding** (`byteChars_decode`): the string-body decoder reads `watAtomText`'s body
  of any byte list back as exactly that list. This holds for every byte, including bytes that
  are not printable and byte lists that are not valid UTF-8.
* **Fallback order** (`renderWatDocument?_byteRoute`): when both original routes fail,
  `renderWatDocument?` is its byte route, as in its production definition. This is one
  direction only: it does not say which route produced a given result.
* **Completeness** (`renderWatDocument?_complete_bytes`): on every `WatByteDocument`, the
  production `renderWatDocument?` succeeds, and the read-back lexer `sexpWatFullExec? .core3`
  returns exactly the tree. The proof splits on the routes in production order and does not
  assume which one answers:
  * routes 1 and 2 are certified by their own original-lexer checks;
  * route 3 succeeds by the byte lexer's document read-back (`sexpWatByteExec?_printDoc`);
  * `sexpWatFullExec?` keeps every byte-lexer result (`sexpWatFullExec?_of_bytes`).
* `watPrintable_bytes`: every `WatPrintable` tree is `WatBytePrintable`, so this extends the
  printable-only `renderWatDocument?_complete`.

This is about trees of atoms. Whether a module's names are valid UTF-8 is not part of it.
-/

@[expose] public section

namespace Silmaril.Wasm.Binaryen.Toolkit

open Silmaril.Formats Silmaril.Formats.SExpEncoding Silmaril.Formats.SExpEncoding.Wat
open Silmaril.Formats.SExpPrinter

/-- **Exact decoding** of `watAtomText`'s escaped body, for every byte list. -/
theorem byteChars_decode (bs : List UInt8) (rest : List Char) :
    byteStrBody? (bs.flatMap Wasm.Wat.Print.byteChars ++ '"' :: rest) =
      some (bs.flatMap Wasm.Wat.Print.byteChars, bs, rest) :=
  Proofs.Wasm.Binaryen.Toolkit.WatRenderBytes.byteChars_decode bs rest

/-- Every `WatPrintable` tree is `WatBytePrintable`. -/
theorem watPrintable_bytes {x : SExp} (h : WatPrintable x) : WatBytePrintable x :=
  Proofs.Wasm.Binaryen.Toolkit.WatRenderBytes.watPrintable_bytes h

/-- The byte route's own check passes on `WatBytePrintable` documents. -/
theorem renderWatByteDocumentWith?_watAtomText_eq {trees : List SExp}
    (h : ∀ x ∈ trees, WatBytePrintable x) :
    renderWatByteDocumentWith? watAtomText (doc trees) =
      some (String.intercalate "\n" (trees.map (printSExp2With watAtomText))) :=
  Proofs.Wasm.Binaryen.Toolkit.WatRenderBytes.renderByte_complete h

/-- **Fallback order**: when both original routes fail, `renderWatDocument?` is the byte route.
One direction only; it does not identify the route from a result. -/
theorem renderWatDocument?_byteRoute {tree : SExp}
    (h₁ : renderWatDocumentWith? watAtomText tree = none)
    (h₂ : renderWatDocumentWith? watPlainUtf8AtomText tree = none) :
    renderWatDocument? tree = renderWatByteDocumentWith? watAtomText tree := by
  simp [renderWatDocument?, h₁, h₂]

/-- **Completeness and exact read-back** of the production renderer on byte documents. -/
theorem renderWatDocument?_complete_bytes {tree : SExp} (h : WatByteDocument tree) :
    ∃ text, renderWatDocument? tree = some text ∧ sexpWatFullExec? .core3 text = some tree :=
  Proofs.Wasm.Binaryen.Toolkit.WatRenderBytes.renderWatDocument_bytes h

/-- The rendered text denotes the tree under the Core 3.0 lexical grammar. -/
theorem renderWatDocument?_complete_bytes_sexpWat {tree : SExp} (h : WatByteDocument tree) :
    ∃ text, renderWatDocument? tree = some text ∧ Wat.sexpWat3 text tree := by
  obtain ⟨text, hr, hf⟩ := renderWatDocument?_complete_bytes h
  exact ⟨text, hr, sexpWat_of_fullExec hf⟩

end Silmaril.Wasm.Binaryen.Toolkit
