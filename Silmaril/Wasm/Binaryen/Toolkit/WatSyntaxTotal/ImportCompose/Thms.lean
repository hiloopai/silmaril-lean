module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.ImportName.Thms
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.ExportName.Thms
import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.ImportCompose.Readback

/-! # Arbitrary UTF-8 import and export names in whole modules

* **Shared dispatch** (`exportsModule_syntax_readback_of_inverses`): the canonical tree of
  `typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es` is read back by
  `parseSupported?` from the per-item inverse capabilities:
  * `ImportInverse` for each import, in the module's context;
  * `ExportInverse` for each export;
  * the existing type, memory, global and function conditions.
  A name condition enters only through those capabilities, so corollaries supply them
  (`numericImportKind_inverse`, `export_inverse_utf8`) without another dispatch.
* **Read-back step** (`canonicalReadback_of_syntax_bytes`): syntax read-back plus
  `WatProfileBytes` gives an exact `canonicalReadback?`.
* **Named corollary** (`exportsModule_canonicalReadback_bytes`): exact `canonicalReadback?` when
  imports satisfy `NumericImportBytesOK` and exports satisfy `NameBytesOK` and `ExportKindOK`.
  `NumericImportBytesOK` means any UTF-8 names whose byte length is below the `u32` bound, with
  the unchanged kind condition: a function-type index below the number of type declarations, or
  a numeric global type.

No predicate is introduced or changed: `NumericImportOK`, `ExportModule`, `ExportName` and
`DataField` are as before. Export indices and memory indices are not checked against the module;
these are read-back statements, not Wasm validation.
-/

@[expose] public section

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

open Silmaril Silmaril.Wasm Silmaril.Wasm.Text

/-- **The shared dispatch**, parameterized by import and export inverse capabilities. -/
theorem exportsModule_syntax_readback_of_inverses {ds : List NumericDecl}
    {ims : List Import} {ms : List MemoryType} {gs : List Global} {fs : List Func}
    {es : List Export} (hd : ∀ d ∈ ds, NumericDeclOK d)
    (hi : ∀ im ∈ ims, ImportInverse
      (moduleContextAll (typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es)) im)
    (hm : ∀ mt ∈ ms, mt.address = .i32) (hg : ∀ g ∈ gs, I32ConstGlobal g)
    (hf : ∀ f ∈ fs, FuncInverse
      (moduleContextAll (typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es)) f)
    (he : ∀ e ∈ es, ExportInverse e) :
    ∃ x, moduleSyntax? (typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es) =
        some x ∧
      Wat.parseSupported? x =
        some (typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es) :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.exportsModule_syntax_readback_of_inverses
    hd hi hm hg hf he

/-- Syntax read-back and the byte profile give an exact `canonicalReadback?`. -/
theorem canonicalReadback_of_syntax_bytes {m : Wasm.Module}
    (hs : ∃ x, moduleSyntax? m = some x ∧ Wat.parseSupported? x = some m)
    (hb : WatProfileBytes m) : canonicalReadback? m = some m :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.canonicalReadback_of_syntax_bytes hs hb

/-- The byte profile for the export module shape with byte-bounded numeric imports. -/
theorem exportsModule_profileBytes {ds : List NumericDecl} {ims : List Import}
    {ms : List MemoryType} {gs : List Global} {fs : List Func} {es : List Export}
    (hd : ∀ d ∈ ds, NumericDeclOK d) (hi : ∀ im ∈ ims, NumericImportBytesOK ds.length im)
    (hg : ∀ g ∈ gs, I32ConstGlobal g) (he : ∀ e ∈ es, NameBytesOK e.name)
    (hf : ∀ f ∈ fs, FuncOK (typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es) f) :
    WatProfileBytes (typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es) :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.exportsModule_profileBytes hd hi hg he hf

/-- **Exact text read-back with arbitrary UTF-8 import and export names.** -/
theorem exportsModule_canonicalReadback_bytes {ds : List NumericDecl} {ims : List Import}
    {ms : List MemoryType} {gs : List Global} {fs : List Func} {es : List Export}
    (hd : ∀ d ∈ ds, NumericDeclOK d) (hi : ∀ im ∈ ims, NumericImportBytesOK ds.length im)
    (hm : ∀ mt ∈ ms, mt.address = .i32) (hg : ∀ g ∈ gs, I32ConstGlobal g)
    (he : ∀ e ∈ es, NameBytesOK e.name ∧ ExportKindOK e.index)
    (hf : ∀ f ∈ fs, FuncOK (typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es) f ∧
      FuncInverse
        (moduleContextAll (typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es)) f) :
    canonicalReadback? (typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es) =
      some (typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es) :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.exportsModule_canonicalReadback_bytes
    hd hi hm hg he hf

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
