module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.TypeImport.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.TypeList.Thms
import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.TypeImport.Readback

/-! # Read-back of numeric types followed by function imports

On `NumericTypeImports` (ordered standalone numeric function types, then ordered function
imports with `NameOK` names and an explicit index into those types):

* **production inverses**: `importSyntax?`/`parseImport?` on a function import
  (`funcImport_inverse`), and one `parseFields?` step on an `import` field;
* **dispatch** (`typeImportModule_syntax_readback`): `moduleSyntax?` emits the type trees then
  the import trees, and `Wat.parseSupported?` returns exactly the module;
* **text** (`numericTypeImports_text_roundtrip`, `numericTypeImports_canonicalReadback`):
  through the existing renderer totality and executable lexer read-back.

These are read-back statements on this subprofile only. They make no claim about Wasm
validation of the module or about other fields.
-/

@[expose] public section

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

open Silmaril Silmaril.Wasm Silmaril.Wasm.Text
open Silmaril.Formats.SExpEncoding.Wat

/-- The production import inverse: on `NameOK` names and a type index the context resolves,
`importSyntax?` succeeds, `parseImport?` reads its tree back, and the tree has the `import`
head the dispatcher keys on. -/
theorem funcImport_inverse {I : Text.Core.IdCtx} {i : FuncImportDecl}
    (hn : NameOK i.1) (hf : NameOK i.2.1) (ht : ∃ ft, functionType? I i.2.2 = some ft) :
    ∃ y, importSyntax? I i.toImport = some y ∧ Wat.parseImport? y = some i.toImport ∧
      ∃ ys, Formats.SExpEncoding.toList? y = some (.atom (.sym "import") :: ys) :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.funcImport_inverse hn hf ht

/-- One `parseFields?` dispatcher step on an `import` field. -/
theorem parseFields_cons_import {y : Text.SExp} {ys : List Text.SExp} {im : Import}
    {m : Wasm.Module}
    (hy : ∃ zs, Formats.SExpEncoding.toList? y = some (.atom (.sym "import") :: zs))
    (hi : Wat.parseImport? y = some im) (hm : Wat.parseFields? ys = some m) :
    Wat.parseFields? (y :: ys) = some { m with imports := im :: m.imports } :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.parseFields?_cons_import hy hi hm

/-- **Production dispatch and syntax-tree read-back.** -/
theorem typeImportModule_syntax_readback {ds : List NumericDecl} {is : List FuncImportDecl}
    (hd : ∀ d ∈ ds, NumericDeclOK d) (hi : ∀ i ∈ is, FuncImportOK ds.length i) :
    ∃ xs ys, (numericTypesModule ds).types.mapM typeSyntax? = some xs ∧
      (is.map FuncImportDecl.toImport).mapM
        (importSyntax? (moduleContextAll (typeImportModule ds is))) = some ys ∧
      moduleSyntax? (typeImportModule ds is) =
        some (Formats.SExpEncoding.doc [L (K "module" :: (xs ++ ys))]) ∧
      Wat.parseSupported? (Formats.SExpEncoding.doc [L (K "module" :: (xs ++ ys))]) =
        some (typeImportModule ds is) :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.typeImportModule_syntax_readback hd hi

theorem numericTypeImports_parserComplete : CanonicalTreeParserComplete NumericTypeImports :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.numericTypeImports_parserComplete

/-- `NumericTypeImports` modules are in the renderer profile. -/
theorem numericTypeImports_profile {m : Wasm.Module} (h : NumericTypeImports m) :
    WatProfile m :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.numericTypeImports_profile h

/-- **Executable round trip with every stage named.** -/
theorem numericTypeImports_text_roundtrip {m : Wasm.Module} (h : NumericTypeImports m) :
    ∃ x text, moduleSyntax? m = some x ∧ renderWatDocument? x = some text ∧
      sexpWatFullExec? .core3 text = some x ∧ Wat.parseSupported? x = some m :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.numericTypeImports_text_roundtrip h

/-- **Executable round trip.** -/
theorem numericTypeImports_canonicalReadback {m : Wasm.Module} (h : NumericTypeImports m) :
    canonicalReadback? m = some m :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.numericTypeImports_canonicalReadback h

/-- With no imports this is #8378's type-list subprofile. -/
theorem numericTypeImports_of_typeList {m : Wasm.Module} (h : NumericTypeList m) :
    NumericTypeImports m := by
  obtain ⟨ds, hd, rfl⟩ := h
  exact ⟨ds, [], hd, by simp, rfl⟩

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
