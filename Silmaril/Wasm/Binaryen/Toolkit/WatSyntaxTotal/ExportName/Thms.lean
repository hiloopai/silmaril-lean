module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.ExportName.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.ExportModule.Thms
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.ByteProfile.Thms
import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.ExportName.Readback

/-! # Exact read-back of modules with arbitrary UTF-8 export names

* **The tree parser already inverts every name.**
  * `name_inverse_utf8`: `nameSyntax?` succeeds on every `String` with the atom of its UTF-8
    encoding, and `Unicode.utf8?` decodes it back. No premise is needed.
  * `export_inverse_utf8`: hence the export inverse needs no condition on the name, only
    `ExportKindOK`. `ExportModule`'s `NameOK` premise came from the printable totality lemma
    used in its proof, not from the parser.
* **S-expression read-back** (`typeImportsMemoriesGlobalsFuncsUtf8ExportsModule_syntax_readback`):
  `ExportModule`'s dispatch with that export step, under the same premises with no name
  condition.
* **Text read-back** (`typeImportsMemoriesGlobalsFuncsUtf8Exports_canonicalReadback`): exact
  `canonicalReadback?` on `TypeImportsMemoriesGlobalsFuncsUtf8Exports`, which **replaces**
  `ExportModule`'s `NameOK` on export names with `NameBytesOK` (UTF-8 byte length below the `u32`
  bound); there is no printable condition on export names. Relative to the name-unrestricted
  S-expression statement above, the text theorem adds only that byte bound. It goes through
  `WatProfileBytes` and `canonicalReadback_of_parserComplete_bytes`.

Import names keep `NumericImportOK` (printable `NameOK`), and data segments are not part of this
subprofile. `ExportModule`'s subprofile embeds into this one
(`typeImportsMemoriesGlobalsFuncsUtf8Exports_of_exports`).
-/

@[expose] public section

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

open Silmaril Silmaril.Wasm Silmaril.Wasm.Text

/-- **Every name** is the string atom of its UTF-8 encoding, which decodes back to it. -/
theorem name_inverse_utf8 (s : String) :
    nameSyntax? s = some (.atom (.str s.toUTF8.data.toList)) ∧
      Unicode.utf8? s.toUTF8.data.toList = some s :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.name_inverse_utf8 s

/-- **The export inverse for any name**, for function, memory and global exports. -/
theorem export_inverse_utf8 {e : Export} (hk : ExportKindOK e.index) : ExportInverse e :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.export_inverse_utf8 hk

/-- **Production dispatch and S-expression read-back** with any export names. -/
theorem typeImportsMemoriesGlobalsFuncsUtf8ExportsModule_syntax_readback {ds : List NumericDecl}
    {ims : List Import} {ms : List MemoryType} {gs : List Global} {fs : List Func}
    {es : List Export}
    (hd : ∀ d ∈ ds, NumericDeclOK d) (hi : ∀ im ∈ ims, NumericImportOK ds.length im)
    (hm : ∀ mt ∈ ms, mt.address = .i32) (hg : ∀ g ∈ gs, I32ConstGlobal g)
    (hf : ∀ f ∈ fs, FuncInverse
      (moduleContextAll (typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es)) f)
    (he : ∀ e ∈ es, ExportKindOK e.index) :
    ∃ x, moduleSyntax? (typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es) =
        some x ∧
      Wat.parseSupported? x =
        some (typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es) :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.utf8ExportsModule_syntax_readback hd hi hm hg hf he

theorem typeImportsMemoriesGlobalsFuncsUtf8Exports_parserComplete :
    CanonicalTreeParserComplete TypeImportsMemoriesGlobalsFuncsUtf8Exports :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.utf8Exports_parserComplete

/-- The subprofile is in the byte profile. -/
theorem typeImportsMemoriesGlobalsFuncsUtf8Exports_profileBytes {m : Wasm.Module}
    (h : TypeImportsMemoriesGlobalsFuncsUtf8Exports m) : WatProfileBytes m :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.utf8Exports_profileBytes h

/-- **Exact text read-back with arbitrary UTF-8 export names.** -/
theorem typeImportsMemoriesGlobalsFuncsUtf8Exports_canonicalReadback {m : Wasm.Module}
    (h : TypeImportsMemoriesGlobalsFuncsUtf8Exports m) : canonicalReadback? m = some m :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.utf8Exports_canonicalReadback h

/-- `ExportModule`'s subprofile is the case with `NameOK` export names. -/
theorem typeImportsMemoriesGlobalsFuncsUtf8Exports_of_exports {m : Wasm.Module}
    (h : TypeImportsMemoriesGlobalsFuncsExports m) :
    TypeImportsMemoriesGlobalsFuncsUtf8Exports m :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.utf8Exports_of_exports h

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
