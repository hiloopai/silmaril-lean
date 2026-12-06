module

public import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.ImportName.Readback

@[expose] public section

/-! # Composing the name capabilities: one shared dispatch and a byte-profile corollary

* The dispatch is `ExportModule`'s shared `exportsModule_syntax_readback_of_inverses`,
  parameterized by `ImportInverse` and `ExportInverse`; the corollary below supplies them.
* `canonicalReadback_of_syntax_bytes`: a module whose canonical tree is read back by
  `parseSupported?`, and which is in `WatProfileBytes`, has an exact `canonicalReadback?`.
* `exportsModule_canonicalReadback_bytes`: the named corollary, with imports satisfying
  `NumericImportBytesOK` (any UTF-8 names under the byte bound, unchanged kind) and exports
  satisfying `NameBytesOK` and `ExportKindOK`. No predicate is introduced or changed.
-/

namespace Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit
open Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
open Silmaril.Wasm.Text
open Silmaril.Formats.SExpEncoding

/-- Syntax read-back and the byte profile give an exact `canonicalReadback?`. -/
theorem canonicalReadback_of_syntax_bytes {m : Wasm.Module}
    (hs : ∃ x, moduleSyntax? m = some x ∧ parseSupported? x = some m)
    (hb : WatProfileBytes m) : canonicalReadback? m = some m := by
  obtain ⟨x, text, hx, ht, hlex⟩ := renderModule_exec_total_bytes hb
  obtain ⟨y, hy, hp⟩ := hs
  rw [hx] at hy
  cases hy
  simp [canonicalReadback?, hx, ht, hlex, hp]

/-- The byte profile for the export module shape with byte-bounded numeric imports. -/
theorem exportsModule_profileBytes {ds : List NumericDecl} {ims : List Import}
    {ms : List MemoryType} {gs : List Global} {fs : List Func} {es : List Export}
    (hd : ∀ d ∈ ds, NumericDeclOK d) (hi : ∀ im ∈ ims, NumericImportBytesOK ds.length im)
    (hg : ∀ g ∈ gs, I32ConstGlobal g) (he : ∀ e ∈ es, NameBytesOK e.name)
    (hf : ∀ f ∈ fs, FuncOK (typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es) f) :
    WatProfileBytes (typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es) := by
  have hp := numericTypeImportsGlobals_profile ⟨ds, [], gs, hd, by simp, hg, rfl⟩
  refine ⟨hp.1, fun im hmem => importBytesOK_of_numericBytes
      (fun _ hx => typeImportsMemoriesGlobalsFuncsExportsModule_funcTypeAt hx) (hi im hmem),
    by simp [typeImportsMemoriesGlobalsFuncsExportsModule, typeImportsMemoriesGlobalsFuncsModule,
      typeImportsMemoriesGlobalsModule, typeImportsGlobalsModule, typeImportsModule,
      numericTypesModule], hp.2.2.2.1,
    by simp [typeImportsMemoriesGlobalsFuncsExportsModule, typeImportsMemoriesGlobalsFuncsModule,
      typeImportsMemoriesGlobalsModule, typeImportsGlobalsModule, typeImportsModule,
      numericTypesModule],
    hf,
    by simp [typeImportsMemoriesGlobalsFuncsExportsModule, typeImportsMemoriesGlobalsFuncsModule,
      typeImportsMemoriesGlobalsModule, typeImportsGlobalsModule, typeImportsModule,
      numericTypesModule],
    by simp [typeImportsMemoriesGlobalsFuncsExportsModule, typeImportsMemoriesGlobalsFuncsModule,
      typeImportsMemoriesGlobalsModule, typeImportsGlobalsModule, typeImportsModule,
      numericTypesModule],
    he⟩

/-- **Exact text read-back with arbitrary UTF-8 import and export names**, as a corollary of the
shared dispatch. -/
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
  canonicalReadback_of_syntax_bytes
    (exportsModule_syntax_readback_of_inverses hd
      (fun im hmem => numericImportKind_inverse
        (fun _ hx => typeImportsMemoriesGlobalsFuncsExportsModule_funcTypeAt hx) (hi im hmem).2.2)
      hm hg (fun f hmem => (hf f hmem).2) (fun e hmem => export_inverse_utf8 (he e hmem).2))
    (exportsModule_profileBytes hd hi hg (fun e hmem => (he e hmem).1)
      (fun f hmem => (hf f hmem).1))

end Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal
