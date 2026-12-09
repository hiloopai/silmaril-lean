module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.GlobalField.Defs

@[expose] public section

/-! # Types, imports, `i32` memories and defined `i32` globals

`typeImportsMemoriesGlobalsModule ds ims ms gs` extends `typeImportsGlobalsModule ds ims gs`
with the memories `ms`, in order. The subprofile is a condition for the canonical text read-back,
not Wasm validation.
-/

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

open Silmaril Silmaril.Wasm

/-- The production inverse of one memory field: `memorySyntax?` succeeds, `parseMemory?` reads
its tree back, and the tree has the `memory` head that `parseFields?` dispatches on. -/
def MemoryInverse (mt : MemoryType) : Prop :=
  ∃ y, memorySyntax? mt = some y ∧ parseMemory? y = some mt ∧
    ∃ ys, Formats.SExpEncoding.toList? y = some (.atom (.sym "memory") :: ys)

/-- Types `ds`, imports `ims`, memories `ms`, then defined globals `gs`, each in order. -/
def typeImportsMemoriesGlobalsModule (ds : List NumericDecl) (ims : List Import)
    (ms : List MemoryType) (gs : List Global) : Wasm.Module :=
  { typeImportsGlobalsModule ds ims gs with memories := ms }

/-- `NumericTypeImportsGlobals` with `i32` memories between the imports and the globals. -/
def NumericTypeImportsMemoriesGlobals (m : Wasm.Module) : Prop :=
  ∃ ds ims ms gs, (∀ d ∈ ds, NumericDeclOK d) ∧ (∀ im ∈ ims, NumericImportOK ds.length im) ∧
    (∀ mt ∈ ms, mt.address = .i32) ∧ (∀ g ∈ gs, I32ConstGlobal g) ∧
    m = typeImportsMemoriesGlobalsModule ds ims ms gs

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
