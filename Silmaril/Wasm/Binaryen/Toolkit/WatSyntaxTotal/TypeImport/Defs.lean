module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.TypeList.Defs

@[expose] public section

/-! # Numeric function types followed by function imports

`typeImportModule ds is` is `numericTypesModule ds` (an ordered list of standalone numeric
function types) followed by the ordered function imports `is`. Each import names its function
type by an explicit index into those declarations. No other field is admitted.

The subprofile is a condition for the canonical text read-back, not Wasm validation.
-/

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

open Silmaril Silmaril.Wasm

/-- A function import: module name, field name, and function type index. -/
abbrev FuncImportDecl := String × String × TypeIdx

/-- The abstract import of a function import declaration. -/
def FuncImportDecl.toImport (i : FuncImportDecl) : Import := ⟨i.1, i.2.1, .func i.2.2⟩

/-- The declarations `ds` in order, then the function imports `is` in order. -/
def typeImportModule (ds : List NumericDecl) (is : List FuncImportDecl) : Wasm.Module :=
  { numericTypesModule ds with imports := is.map FuncImportDecl.toImport }

/-- Both names are printed literally (`NameOK`, as in `WatProfile`), and the type index is one
of the `n` declared types. -/
def FuncImportOK (n : Nat) (i : FuncImportDecl) : Prop :=
  NameOK i.1 ∧ NameOK i.2.1 ∧ i.2.2.toNat < n

/-- Covered numeric type declarations followed by covered function imports. -/
def NumericTypeImports (m : Wasm.Module) : Prop :=
  ∃ ds is, (∀ d ∈ ds, NumericDeclOK d) ∧ (∀ i ∈ is, FuncImportOK ds.length i) ∧
    m = typeImportModule ds is

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
