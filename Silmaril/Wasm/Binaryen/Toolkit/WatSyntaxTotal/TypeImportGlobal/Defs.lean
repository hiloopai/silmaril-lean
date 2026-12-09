module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.TypeImport.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatParse

@[expose] public section

/-! # Numeric function types followed by function and global imports

`typeImportsModule ds ims` is `numericTypesModule ds` followed by the imports `ims`, in order.
`NumericImportOK` admits function imports with an explicit index into the declared types, as in
`NumericTypeImports`, and global imports of a numeric value type with either mutability, in any
interleaving. Both names of every import are `NameOK`.

The subprofile is a condition for the canonical text read-back, not Wasm validation.
-/

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

open Silmaril Silmaril.Wasm

/-- The declarations `ds` in order, then the imports `ims` in order. -/
def typeImportsModule (ds : List NumericDecl) (ims : List Import) : Wasm.Module :=
  { numericTypesModule ds with imports := ims }

/-- The import kinds covered by the read-back: a function import whose type index is one of the
`n` declared types, or a global import of a `NumVal` type (`const` or `var`). -/
def NumericImportKindOK (n : Nat) : ExternType → Prop
  | .func x => x.toNat < n
  | .global g => NumVal g.value
  | _ => False

/-- Both names are printed literally (`NameOK`) and the import kind is covered. -/
def NumericImportOK (n : Nat) (im : Import) : Prop :=
  NameOK im.moduleName ∧ NameOK im.name ∧ NumericImportKindOK n im.type

/-- Covered numeric type declarations followed by covered function and global imports. -/
def NumericTypeMixedImports (m : Wasm.Module) : Prop :=
  ∃ ds ims, (∀ d ∈ ds, NumericDeclOK d) ∧ (∀ im ∈ ims, NumericImportOK ds.length im) ∧
    m = typeImportsModule ds ims

/-- The production inverse of one import field in context `I`: `importSyntax?` succeeds,
`parseImport?` reads its tree back, and the tree has the `import` head that `parseFields?`
dispatches on. Import kinds compose with the import-list read-back by proving this alone. -/
def ImportInverse (I : Text.Core.IdCtx) (im : Import) : Prop :=
  ∃ y, importSyntax? I im = some y ∧ parseImport? y = some im ∧
    ∃ ys, Formats.SExpEncoding.toList? y = some (.atom (.sym "import") :: ys)

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
