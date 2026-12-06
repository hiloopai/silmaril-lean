module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.NumGlobal.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.ConstFunction.Defs

@[expose] public section

/-! # Modules ending in exports, with any read-back globals

`GlobalReadback g` is the reusable condition on a defined global: the renderer accepts it
(`GlobalOK`) and the production builder and parser invert each other on it (`GlobalInverse`).
`ReadbackGlobalsFuncsExports` is the module shape of `TypeImportsMemoriesGlobalsFuncsExports`
(types, numeric imports, i32 memories, globals, functions, exports) with `GlobalReadback` globals
instead of `I32ConstGlobal` ones; the function conditions stay explicit, as there.

`NumConstFunctionsExports` instantiates it: #8571's `ConstFunctionsExports` (i32/f32/f64 constant
functions) with #8592's `NumConstGlobal` globals (i32/i64/f32/f64, either mutability, any bits).
These are conditions for canonical text read-back, not Wasm validation.
-/

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

open Silmaril Silmaril.Wasm

/-- A defined global the renderer accepts and the production parser reads back. -/
def GlobalReadback (g : Global) : Prop :=
  GlobalOK g ∧ GlobalInverse g

/-- `TypeImportsMemoriesGlobalsFuncsExports` with `GlobalReadback` globals. -/
def ReadbackGlobalsFuncsExports (m : Wasm.Module) : Prop :=
  ∃ ds ims ms gs fs es, (∀ d ∈ ds, NumericDeclOK d) ∧
    (∀ im ∈ ims, NumericImportOK ds.length im) ∧ (∀ mt ∈ ms, mt.address = .i32) ∧
    (∀ g ∈ gs, GlobalReadback g) ∧ (∀ e ∈ es, NameOK e.name ∧ ExportKindOK e.index) ∧
    m = typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es ∧
    ∀ f ∈ fs, FuncOK m f ∧ FuncInverse (moduleContextAll m) f

/-- `ConstFunctionsExports` with `NumConstGlobal` globals. -/
def NumConstFunctionsExports (m : Wasm.Module) : Prop :=
  ∃ ds ims ms gs fs es, (∀ d ∈ ds, NumericDeclOK d) ∧
    (∀ im ∈ ims, NumericImportOK ds.length im) ∧ (∀ mt ∈ ms, mt.address = .i32) ∧
    (∀ g ∈ gs, NumConstGlobal g) ∧ (∀ f ∈ fs, ConstFunctionIn ds f) ∧
    (∀ e ∈ es, NameOK e.name ∧ ExportKindOK e.index) ∧
    m = typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
