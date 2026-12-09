module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.FloatFunction.Defs

@[expose] public section

/-! # Modules with mixed i32/f32/f64 constant functions and exports

`ConstFunctionsExports` is the shape of `TypeImportsMemoriesGlobalsFuncsExports` (one shared list of
declared numeric types, numeric imports, i32 memories, `i32.const` globals, functions and exports)
where every defined function is either `i32ConstFunction x b` or `floatConstFunction x t b`, with
a parameterless declared type. It is a condition for canonical text read-back, not Wasm validation.
-/

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

open Silmaril Silmaril.Wasm

/-- An `i32.const` function or a float-constant function, with a parameterless declared type. -/
def ConstFunctionIn (ds : List NumericDecl) (f : Func) : Prop :=
  I32ConstFunctionIn ds f ∨ FloatConstFunctionIn ds f

/-- The shared module shape with `ConstFunctionIn` functions. -/
def ConstFunctionsExports (m : Wasm.Module) : Prop :=
  ∃ ds ims ms gs fs es, (∀ d ∈ ds, NumericDeclOK d) ∧
    (∀ im ∈ ims, NumericImportOK ds.length im) ∧ (∀ mt ∈ ms, mt.address = .i32) ∧
    (∀ g ∈ gs, I32ConstGlobal g) ∧ (∀ f ∈ fs, ConstFunctionIn ds f) ∧
    (∀ e ∈ es, NameOK e.name ∧ ExportKindOK e.index) ∧
    m = typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
