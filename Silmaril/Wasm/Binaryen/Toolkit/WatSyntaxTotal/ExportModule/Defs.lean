module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.FunctionField.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.ExportField.Defs

@[expose] public section

/-! # Modules ending in exports

`typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es` extends #8409's module with the
exports `es`, in order; exports are the last field group in `moduleSyntax?` order. The subprofile
keeps #8409's explicit per-function conditions and admits `NameOK` function, memory and global
exports (#8413's domain). Export indices are not checked against the module: this is a condition
for the canonical text read-back, not Wasm validation.
-/

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

open Silmaril Silmaril.Wasm

/-- Types, imports, memories, globals, functions, then exports, each in order. -/
def typeImportsMemoriesGlobalsFuncsExportsModule (ds : List NumericDecl) (ims : List Import)
    (ms : List MemoryType) (gs : List Global) (fs : List Func) (es : List Export) :
    Wasm.Module :=
  { typeImportsMemoriesGlobalsFuncsModule ds ims ms gs fs with exports := es }

/-- `TypeImportsMemoriesGlobalsFuncs` followed by covered exports. The function conditions
(`FuncOK`, `FuncInverse`) stay explicit membership conditions. -/
def TypeImportsMemoriesGlobalsFuncsExports (m : Wasm.Module) : Prop :=
  ∃ ds ims ms gs fs es, (∀ d ∈ ds, NumericDeclOK d) ∧
    (∀ im ∈ ims, NumericImportOK ds.length im) ∧ (∀ mt ∈ ms, mt.address = .i32) ∧
    (∀ g ∈ gs, I32ConstGlobal g) ∧ (∀ e ∈ es, NameOK e.name ∧ ExportKindOK e.index) ∧
    m = typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es ∧
    ∀ f ∈ fs, FuncOK m f ∧ FuncInverse (moduleContextAll m) f

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
