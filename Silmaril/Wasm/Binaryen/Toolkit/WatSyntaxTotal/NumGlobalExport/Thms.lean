module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.NumGlobalExport.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.NumGlobal.Thms
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.ConstFunction.Thms
import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.NumGlobalExport.Readback

/-! # Modules ending in exports, with any read-back globals

* **reusable profile** (`ReadbackGlobalsFuncsExports`): #8416's export-module dispatch with each
  global given only by `GlobalReadback` (`GlobalOK ∧ GlobalInverse`), so any future global form
  with a production inverse composes without restating dispatch. The executable text round trip is
  `readbackGlobalsFuncsExports_text_roundtrip`/`_canonicalReadback`.
* **instance** (`NumConstFunctionsExports`): #8571's mixed i32/f32/f64 constant functions and
  exports, with #8592's `NumConstGlobal` globals (`numConstFunctionsExports_canonicalReadback`).
* **inclusions**: #8416's `TypeImportsMemoriesGlobalsFuncsExports` and #8571's
  `ConstFunctionsExports` are contained; their own theorems are unchanged.

Text read-back, not Wasm validation.
-/

@[expose] public section

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

open Silmaril Silmaril.Wasm Silmaril.Wasm.Text
open Silmaril.Formats.SExpEncoding.Wat

/-- `NumConstGlobal` globals satisfy the reusable condition. -/
theorem numConstGlobal_readback {g : Global} (h : NumConstGlobal g) : GlobalReadback g :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.numConstGlobal_readback h

/-- **Production dispatch and syntax-tree read-back** under `GlobalInverse` globals and
`FuncInverse` functions. -/
theorem readbackGlobalsFuncsExports_syntax_readback {ds : List NumericDecl}
    {ims : List Import} {ms : List MemoryType} {gs : List Global} {fs : List Func}
    {es : List Export}
    (hd : ∀ d ∈ ds, NumericDeclOK d) (hi : ∀ im ∈ ims, NumericImportOK ds.length im)
    (hm : ∀ mt ∈ ms, mt.address = .i32) (hg : ∀ g ∈ gs, GlobalInverse g)
    (hf : ∀ f ∈ fs, FuncInverse
      (moduleContextAll (typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es)) f)
    (he : ∀ e ∈ es, NameOK e.name ∧ ExportKindOK e.index) :
    ∃ x, moduleSyntax? (typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es) =
        some x ∧
      Wat.parseSupported? x =
        some (typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es) :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.readbackGlobalsFuncsExports_syntax_readback
    hd hi hm hg hf he

theorem readbackGlobalsFuncsExports_parserComplete :
    CanonicalTreeParserComplete ReadbackGlobalsFuncsExports :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.readbackGlobalsFuncsExports_parserComplete

theorem readbackGlobalsFuncsExports_profile {m : Wasm.Module}
    (h : ReadbackGlobalsFuncsExports m) : WatProfile m :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.readbackGlobalsFuncsExports_profile h

/-- **Executable round trip with every stage named.** -/
theorem readbackGlobalsFuncsExports_text_roundtrip {m : Wasm.Module}
    (h : ReadbackGlobalsFuncsExports m) :
    ∃ x text, moduleSyntax? m = some x ∧ renderWatDocument? x = some text ∧
      sexpWatFullExec? .core3 text = some x ∧ Wat.parseSupported? x = some m :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.readbackGlobalsFuncsExports_text_roundtrip h

/-- **Executable round trip.** -/
theorem readbackGlobalsFuncsExports_canonicalReadback {m : Wasm.Module}
    (h : ReadbackGlobalsFuncsExports m) : canonicalReadback? m = some m :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.readbackGlobalsFuncsExports_canonicalReadback h

/-- #8416's i32-global subprofile is included. -/
theorem readbackGlobalsFuncsExports_of_i32 {m : Wasm.Module}
    (h : TypeImportsMemoriesGlobalsFuncsExports m) : ReadbackGlobalsFuncsExports m :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.readbackGlobalsFuncsExports_of_i32 h

/-- Every global and function condition of the numeric-global instance is discharged. -/
theorem numConstFunctionsExports_member {m : Wasm.Module} (h : NumConstFunctionsExports m) :
    ReadbackGlobalsFuncsExports m :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.numConstFunctionsExports_member h

/-- #8571's i32-global subprofile is included. -/
theorem numConstFunctionsExports_of_const {m : Wasm.Module} (h : ConstFunctionsExports m) :
    NumConstFunctionsExports m :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.numConstFunctionsExports_of_const h

/-- **Executable round trip with every stage named.** -/
theorem numConstFunctionsExports_text_roundtrip {m : Wasm.Module}
    (h : NumConstFunctionsExports m) :
    ∃ x text, moduleSyntax? m = some x ∧ renderWatDocument? x = some text ∧
      sexpWatFullExec? .core3 text = some x ∧ Wat.parseSupported? x = some m :=
  readbackGlobalsFuncsExports_text_roundtrip (numConstFunctionsExports_member h)

/-- **Executable round trip.** -/
theorem numConstFunctionsExports_canonicalReadback {m : Wasm.Module}
    (h : NumConstFunctionsExports m) : canonicalReadback? m = some m :=
  readbackGlobalsFuncsExports_canonicalReadback (numConstFunctionsExports_member h)

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
