module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.ByteProfile.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Readback
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.DataField.Defs
public import Silmaril.Formats.SExp.EncodingWatFullLexer
import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.ByteProfile.Readback

/-! # The byte profile: text read-back without the printable-byte restriction

* **Profile:** `watProfile_bytes` gives `WatProfile → WatProfileBytes`, so every existing
  subprofile is covered.
* **Canonical syntax** (`moduleSyntax?_outBytes`): under `WatProfileBytes` the canonical builder
  succeeds and its tree is a `WatByteDocument`.
* **Text** (`renderModule_exec_total_bytes`): the production renderer succeeds on that tree and
  the read-back lexer returns it exactly. This is the byte-profile counterpart of
  `renderModule_exec_total`.
* **Read-back** (`canonicalReadback_of_parserComplete_bytes`): any `CanonicalTreeParserComplete`
  subprofile whose modules satisfy `WatProfileBytes` has an exact `canonicalReadback?`.

The two string sources stay distinct:

* **Raw data bytes.** `numericTypeImportsMemoriesGlobalsData_canonicalReadback_bytes` is
  `DataField`'s read-back with only `U32Len` on each payload. Any bytes are allowed, including
  non-printable bytes and payloads that are not valid UTF-8. Its import names are **still**
  restricted by the subprofile's own `NumericImportOK` (printable `NameOK`), which is unchanged.
* **UTF-8 names.** `nameSyntax?_outBytes`: any `String` name whose UTF-8 byte length is below the
  `u32` bound is the string atom of its UTF-8 encoding and is byte-printable, and `Unicode.utf8?`
  decodes that encoding back to the name. Names are valid UTF-8 by type. This is an atom-level
  statement.
* **Existing subprofiles are unchanged.** Every existing parser-completeness subprofile keeps its
  import and export name restriction (`NameOK`, printable) inside its own predicate, so no full
  module `canonicalReadback?` theorem for a non-ASCII name follows from this file. The
  non-ASCII module check in `ByteProfile/Example` is executable evidence only.
-/

@[expose] public section

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

open Silmaril Silmaril.Wasm Silmaril.Wasm.Text
open Silmaril.Formats.SExpEncoding Silmaril.Formats.SExpEncoding.Wat

/-- Every `WatProfile` module is in the byte profile. -/
theorem watProfile_bytes {m : Wasm.Module} (h : WatProfile m) : WatProfileBytes m :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.watProfile_bytes h

/-- **A UTF-8 name**: its canonical tree is the string atom of `s.toUTF8`, byte-printable, and
the encoding decodes back to `s`. -/
theorem nameSyntax?_outBytes {s : String} (h : NameBytesOK s) :
    nameSyntax? s = some (.atom (.str s.toUTF8.data.toList)) ∧
      WatBytePrintable (.atom (.str s.toUTF8.data.toList) : Text.SExp) ∧
      Unicode.utf8? s.toUTF8.data.toList = some s :=
  ⟨(Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.nameSyntax?_outB h).1,
    (Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.nameSyntax?_outB h).2, Unicode.utf8?_utf8 s⟩

/-- **Canonical syntax under the byte profile** is a byte document. -/
theorem moduleSyntax?_outBytes {m : Wasm.Module} (h : WatProfileBytes m) :
    ∃ x, moduleSyntax? m = some x ∧ WatByteDocument x :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.moduleSyntax?_outB h

/-- **Renderer and read-back lexer under the byte profile.** -/
theorem renderModule_exec_total_bytes {m : Wasm.Module} (h : WatProfileBytes m) :
    ∃ x text, moduleSyntax? m = some x ∧ renderWatDocument? x = some text ∧
      sexpWatFullExec? .core3 text = some x :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.renderModule_exec_total_bytes h

/-- **Exact text read-back** from canonical-tree parser completeness and the byte profile. -/
theorem canonicalReadback_of_parserComplete_bytes {P : Wasm.Module → Prop}
    (hc : CanonicalTreeParserComplete P) {m : Wasm.Module} (hp : P m) (hb : WatProfileBytes m) :
    canonicalReadback? m = some m :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.canonicalReadback_of_parserComplete_bytes hc hp hb

/-- `DataField`'s subprofile is in the byte profile when every payload fits the `u32` bound. -/
theorem numericTypeImportsMemoriesGlobalsData_profileBytes {m : Wasm.Module}
    (h : NumericTypeImportsMemoriesGlobalsData m) (hl : ∀ d ∈ m.data, U32Len d.bytes.data.toList) :
    WatProfileBytes m :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.dataSubprofile_profileBytes h hl

/-- **Raw data bytes**: `DataField`'s exact text read-back with only the `u32` bound on each
payload, with no printable or UTF-8 condition. -/
theorem numericTypeImportsMemoriesGlobalsData_canonicalReadback_bytes {m : Wasm.Module}
    (h : NumericTypeImportsMemoriesGlobalsData m) (hl : ∀ d ∈ m.data, U32Len d.bytes.data.toList) :
    canonicalReadback? m = some m :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.dataSubprofile_canonicalReadback_bytes h hl

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
