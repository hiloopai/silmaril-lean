module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.ExportModule.Defs

@[expose] public section

/-! # Modules with defined `i32.const` functions and exports

`I32ConstFunctionsExports` is #8416's module shape where every defined function is #8418's
`i32ConstFunction x b` and its type index `x` names a declared numeric type with no parameters.
Unlike `TypeImportsMemoriesGlobalsFuncsExports`, no function inverse appears as a condition: it is
discharged by #8418's public `function_parser_inverse`. This is a condition for the canonical text
read-back, not Wasm validation (export indices, result types and bodies are not type-checked).
-/

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

open Silmaril Silmaril.Wasm

/-- A defined function `i32ConstFunction x b` whose type index names a parameterless declared
type in `ds`. -/
def I32ConstFunctionIn (ds : List NumericDecl) (f : Func) : Prop :=
  ∃ x b rs, f = i32ConstFunction x b ∧ ds[x.toNat]? = some ([], rs)

/-- #8416's subprofile shape with `I32ConstFunctionIn` functions and no explicit
function-inverse condition. -/
def I32ConstFunctionsExports (m : Wasm.Module) : Prop :=
  ∃ ds ims ms gs fs es, (∀ d ∈ ds, NumericDeclOK d) ∧
    (∀ im ∈ ims, NumericImportOK ds.length im) ∧ (∀ mt ∈ ms, mt.address = .i32) ∧
    (∀ g ∈ gs, I32ConstGlobal g) ∧ (∀ f ∈ fs, I32ConstFunctionIn ds f) ∧
    (∀ e ∈ es, NameOK e.name ∧ ExportKindOK e.index) ∧
    m = typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
