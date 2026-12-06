module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.ExportModule.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.FunctionField.Thms
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.ExportField.Thms
import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.ExportModule.Readback

/-! # Read-back of modules ending in exports

* **dispatch** (`typeImportsMemoriesGlobalsFuncsExportsModule_syntax_readback`): from the export
  suffix (#8413's `exports_inverse_append`) back through functions (#8409, under explicit
  `FuncInverse` premises), globals, memories, imports and types;
* **text** (`typeImportsMemoriesGlobalsFuncsExports_text_roundtrip`,
  `typeImportsMemoriesGlobalsFuncsExports_canonicalReadback`): through the production document
  text bridge (`renderModule_exec_total`, `canonicalReadback?_eq`) on
  `TypeImportsMemoriesGlobalsFuncsExports`, whose function conditions are explicit.

Function inverses enter only as explicit `FuncInverse` premises (membership conditions of the
subprofile); none is discharged for a defined function here. An instance with an exported
*defined* function awaits that single-field inverse. Export indices are not checked against the
module, and tag and table exports are excluded: these are text read-back statements, not Wasm
validation.
-/

@[expose] public section

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

open Silmaril Silmaril.Wasm Silmaril.Wasm.Text
open Silmaril.Formats.SExpEncoding.Wat

open Proofs.Wasm.Binaryen.Toolkit in
/-- **Production dispatch and syntax-tree read-back.** -/
theorem typeImportsMemoriesGlobalsFuncsExportsModule_syntax_readback {ds : List NumericDecl}
    {ims : List Import} {ms : List MemoryType} {gs : List Global} {fs : List Func}
    {es : List Export}
    (hd : ∀ d ∈ ds, NumericDeclOK d) (hi : ∀ im ∈ ims, NumericImportOK ds.length im)
    (hm : ∀ mt ∈ ms, mt.address = .i32) (hg : ∀ g ∈ gs, I32ConstGlobal g)
    (hf : ∀ f ∈ fs, FuncInverse
      (moduleContextAll (typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es)) f)
    (he : ∀ e ∈ es, NameOK e.name ∧ ExportKindOK e.index) :
    ∃ x, moduleSyntax? (typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es) =
        some x ∧
      Wat.parseSupported? x =
        some (typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es) :=
  WatSyntaxTotal.typeImportsMemoriesGlobalsFuncsExportsModule_syntax_readback hd hi hm hg hf he

theorem typeImportsMemoriesGlobalsFuncsExports_parserComplete :
    CanonicalTreeParserComplete TypeImportsMemoriesGlobalsFuncsExports :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.typeImportsMemoriesGlobalsFuncsExports_parserComplete

/-- `TypeImportsMemoriesGlobalsFuncsExports` modules are in the renderer profile. -/
theorem typeImportsMemoriesGlobalsFuncsExports_profile {m : Wasm.Module}
    (h : TypeImportsMemoriesGlobalsFuncsExports m) : WatProfile m :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.typeImportsMemoriesGlobalsFuncsExports_profile h

/-- **Executable round trip with every stage named**, through the production document text
bridge. -/
theorem typeImportsMemoriesGlobalsFuncsExports_text_roundtrip {m : Wasm.Module}
    (h : TypeImportsMemoriesGlobalsFuncsExports m) :
    ∃ x text, moduleSyntax? m = some x ∧ renderWatDocument? x = some text ∧
      sexpWatFullExec? .core3 text = some x ∧ Wat.parseSupported? x = some m :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.typeImportsMemoriesGlobalsFuncsExports_text_roundtrip
    h

open Proofs.Wasm.Binaryen.Toolkit in
/-- **Executable round trip.** -/
theorem typeImportsMemoriesGlobalsFuncsExports_canonicalReadback {m : Wasm.Module}
    (h : TypeImportsMemoriesGlobalsFuncsExports m) : canonicalReadback? m = some m :=
  WatSyntaxTotal.typeImportsMemoriesGlobalsFuncsExports_canonicalReadback h

/-- #8409's subprofile is the case with no exports. -/
theorem typeImportsMemoriesGlobalsFuncsExports_of_funcs {m : Wasm.Module}
    (h : TypeImportsMemoriesGlobalsFuncs m) : TypeImportsMemoriesGlobalsFuncsExports m :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.typeImportsMemoriesGlobalsFuncsExports_of_funcs h

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
