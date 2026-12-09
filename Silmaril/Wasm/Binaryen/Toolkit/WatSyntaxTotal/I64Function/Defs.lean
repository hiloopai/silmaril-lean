module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.NumGlobalExport.Defs

@[expose] public section

/-! # Defined `i64.const` functions

`i64ConstFunction x b` has no locals and the body `i64.const b`, for any 64-bit pattern `b`.
`NumConstFunctionIn` adds it to #8571's `ConstFunctionIn` (i32/f32/f64 constant bodies), and
`NumFunctionsExports` is #8595's `NumConstFunctionsExports` (numeric globals, exports) with these
functions. Each function's type index names a parameterless declared numeric type; result types and
export indices are not type-checked. A condition for canonical text read-back, not Wasm
validation.
-/

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

open Silmaril Silmaril.Wasm

/-- A function with no locals whose body is one `i64.const`. -/
def i64ConstFunction (type : TypeIdx) (b : BitVec IntType.i64.width) : Func :=
  ⟨type, [], [.intConst .i64 b]⟩

/-- `i64ConstFunction x b` whose type index names a parameterless declared type in `ds`. -/
def I64ConstFunctionIn (ds : List NumericDecl) (f : Func) : Prop :=
  ∃ x b rs, f = i64ConstFunction x b ∧ ds[x.toNat]? = some ([], rs)

/-- An i32, i64, f32 or f64 constant function with a parameterless declared type. -/
def NumConstFunctionIn (ds : List NumericDecl) (f : Func) : Prop :=
  ConstFunctionIn ds f ∨ I64ConstFunctionIn ds f

/-- `NumConstFunctionsExports` with `NumConstFunctionIn` functions. -/
def NumFunctionsExports (m : Wasm.Module) : Prop :=
  ∃ ds ims ms gs fs es, (∀ d ∈ ds, NumericDeclOK d) ∧
    (∀ im ∈ ims, NumericImportOK ds.length im) ∧ (∀ mt ∈ ms, mt.address = .i32) ∧
    (∀ g ∈ gs, NumConstGlobal g) ∧ (∀ f ∈ fs, NumConstFunctionIn ds f) ∧
    (∀ e ∈ es, NameOK e.name ∧ ExportKindOK e.index) ∧
    m = typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
