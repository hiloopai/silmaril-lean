module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.FunctionExport.Defs

@[expose] public section

/-! # Modules with defined float-constant functions and exports

`FloatConstFunctionsExports` is the module shape of `I32ConstFunctionsExports` (types, numeric
imports, i32 memories, `i32.const` globals, functions, exports, in that order) where every defined
function is `floatConstFunction x t b`: no locals, a body of one `f32.const` or `f64.const` with
any bits, and a type index naming a declared numeric type with no parameters. It is a condition
for canonical text read-back, not Wasm validation (result types and export indices are not
type-checked).
-/

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

open Silmaril Silmaril.Wasm

/-- A function with no locals whose body is one float constant. -/
def floatConstFunction (type : TypeIdx) (t : FloatType) (b : BitVec t.width) : Func :=
  ⟨type, [], [.floatConst t b]⟩

/-- `floatConstFunction x t b` whose type index names a parameterless declared type in `ds`. -/
def FloatConstFunctionIn (ds : List NumericDecl) (f : Func) : Prop :=
  ∃ x t b rs, f = floatConstFunction x t b ∧ ds[x.toNat]? = some ([], rs)

/-- The `I32ConstFunctionsExports` shape with `FloatConstFunctionIn` functions. -/
def FloatConstFunctionsExports (m : Wasm.Module) : Prop :=
  ∃ ds ims ms gs fs es, (∀ d ∈ ds, NumericDeclOK d) ∧
    (∀ im ∈ ims, NumericImportOK ds.length im) ∧ (∀ mt ∈ ms, mt.address = .i32) ∧
    (∀ g ∈ gs, I32ConstGlobal g) ∧ (∀ f ∈ fs, FloatConstFunctionIn ds f) ∧
    (∀ e ∈ es, NameOK e.name ∧ ExportKindOK e.index) ∧
    m = typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
