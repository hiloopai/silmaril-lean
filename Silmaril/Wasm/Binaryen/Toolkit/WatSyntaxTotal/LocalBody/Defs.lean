module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.StraightBody.Defs

@[expose] public section

/-! # Straight-line bodies with parameters, locals and local access

`LocalStraightInstr` extends #8605's `NumStraightInstr` with `local.get`, `local.set` and
`local.tee` at any index. `LocalFunctionIn` admits a function whose declared type may have
parameters, whose locals are numeric, and whose body is made of these instructions;
`LocalFunctionsExports` is #8605's `StraightFunctionsExports` with these functions.

Core local indices are anonymous: parameters come first, then locals. Indices are **not** checked
against the number of parameters and locals, and operand stacks and result types are not checked.
This is a condition for canonical text read-back, not scope or stack validation.
-/

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

open Silmaril Silmaril.Wasm

/-- Numeric constants, binary operators and local access. -/
inductive LocalStraightInstr : Instr → Prop where
  | num {i : Instr} (h : NumStraightInstr i) : LocalStraightInstr i
  | localGet (x : LocalIdx) : LocalStraightInstr (.localGet x)
  | localSet (x : LocalIdx) : LocalStraightInstr (.localSet x)
  | localTee (x : LocalIdx) : LocalStraightInstr (.localTee x)

/-- Numeric locals, a declared type in `ds` (any parameters), and a `LocalStraightInstr` body. -/
def LocalFunctionIn (ds : List NumericDecl) (f : Func) : Prop :=
  (∀ t ∈ f.locals, NumVal t) ∧ f.locals.length < 2 ^ 32 ∧
    (∀ i ∈ f.body, LocalStraightInstr i) ∧ ∃ ps rs, ds[f.type.toNat]? = some (ps, rs)

/-- `StraightFunctionsExports` with `LocalFunctionIn` functions. -/
def LocalFunctionsExports (m : Wasm.Module) : Prop :=
  ∃ ds ims ms gs fs es, (∀ d ∈ ds, NumericDeclOK d) ∧
    (∀ im ∈ ims, NumericImportOK ds.length im) ∧ (∀ mt ∈ ms, mt.address = .i32) ∧
    (∀ g ∈ gs, NumConstGlobal g) ∧ (∀ f ∈ fs, LocalFunctionIn ds f) ∧
    (∀ e ∈ es, NameOK e.name ∧ ExportKindOK e.index) ∧
    m = typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
