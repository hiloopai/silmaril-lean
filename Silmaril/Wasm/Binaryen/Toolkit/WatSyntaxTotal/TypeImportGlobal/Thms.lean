module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.TypeImportGlobal.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.TypeImport.Thms
import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.TypeImportGlobal.Readback

/-! # Read-back of numeric types followed by function and global imports

On `NumericTypeMixedImports` (ordered standalone numeric function types, then ordered function
and numeric global imports in any interleaving):

* **production inverses**: `globalTypeSyntax?`/`parseGlobalType?` for both mutabilities, and
  `ImportInverse` for numeric global and covered function imports;
* **generic import-list step** (`imports_inverse_append`): any imports satisfying
  `ImportInverse`, over any already-parsed tail;
* **dispatch** (`typeImportsModule_syntax_readback`) and **text**
  (`numericTypeMixedImports_text_roundtrip`, `numericTypeMixedImports_canonicalReadback`).

These are read-back statements on this subprofile only, not Wasm validation.
-/

@[expose] public section

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

open Silmaril Silmaril.Wasm Silmaril.Wasm.Text
open Silmaril.Formats.SExpEncoding.Wat

theorem globalType_inverse {g : GlobalType} (h : NumVal g.value) :
    ∃ y, globalTypeSyntax? g = some y ∧ Wat.parseGlobalType? y = some g :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.globalType_inverse h

theorem globalImport_inverse {I : Text.Core.IdCtx} {a b : String} {g : GlobalType}
    (hn : NameOK a) (hf : NameOK b) (hg : NumVal g.value) :
    ImportInverse I ⟨a, b, .global g⟩ :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.globalImport_inverse hn hf hg

/-- **Generic import-list step.** Imports whose production inverse holds are dispatched in
order over any tail `parseFields?` has already read. -/
theorem imports_inverse_append {I : Text.Core.IdCtx} {ims : List Import}
    (h : ∀ im ∈ ims, ImportInverse I im) {rest : List Text.SExp} {m : Wasm.Module}
    (hm : Wat.parseFields? rest = some m) :
    ∃ ys, ims.mapM (importSyntax? I) = some ys ∧
      Wat.parseFields? (ys ++ rest) = some { m with imports := ims ++ m.imports } :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.imports_inverse_append h hm

/-- **Production dispatch and syntax-tree read-back.** -/
theorem typeImportsModule_syntax_readback {ds : List NumericDecl} {ims : List Import}
    (hd : ∀ d ∈ ds, NumericDeclOK d) (hi : ∀ im ∈ ims, NumericImportOK ds.length im) :
    ∃ xs ys, (numericTypesModule ds).types.mapM typeSyntax? = some xs ∧
      ims.mapM (importSyntax? (moduleContextAll (typeImportsModule ds ims))) = some ys ∧
      moduleSyntax? (typeImportsModule ds ims) =
        some (Formats.SExpEncoding.doc [L (K "module" :: (xs ++ ys))]) ∧
      Wat.parseSupported? (Formats.SExpEncoding.doc [L (K "module" :: (xs ++ ys))]) =
        some (typeImportsModule ds ims) :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.typeImportsModule_syntax_readback hd hi

theorem numericTypeMixedImports_parserComplete :
    CanonicalTreeParserComplete NumericTypeMixedImports :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.numericTypeMixedImports_parserComplete

/-- `NumericTypeMixedImports` modules are in the renderer profile. -/
theorem numericTypeMixedImports_profile {m : Wasm.Module} (h : NumericTypeMixedImports m) :
    WatProfile m :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.numericTypeMixedImports_profile h

/-- **Executable round trip with every stage named.** -/
theorem numericTypeMixedImports_text_roundtrip {m : Wasm.Module}
    (h : NumericTypeMixedImports m) :
    ∃ x text, moduleSyntax? m = some x ∧ renderWatDocument? x = some text ∧
      sexpWatFullExec? .core3 text = some x ∧ Wat.parseSupported? x = some m :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.numericTypeMixedImports_text_roundtrip h

/-- **Executable round trip.** -/
theorem numericTypeMixedImports_canonicalReadback {m : Wasm.Module}
    (h : NumericTypeMixedImports m) : canonicalReadback? m = some m :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.numericTypeMixedImports_canonicalReadback h

/-- #8383's subprofile is the case with function imports only. -/
theorem numericTypeMixedImports_of_typeImports {m : Wasm.Module} (h : NumericTypeImports m) :
    NumericTypeMixedImports m :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.numericTypeMixedImports_of_typeImports h

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
