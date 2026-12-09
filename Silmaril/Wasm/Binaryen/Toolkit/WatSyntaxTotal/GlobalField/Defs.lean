module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.TypeImportGlobal.Defs

@[expose] public section

/-! # Defined `i32` globals with an `i32.const` initializer

`I32ConstGlobal g` admits a defined global of type `i32` or `(mut i32)` whose initializer is a
single `i32.const b`, for every bit pattern `b`. No other initializer is admitted.

`typeImportsGlobalsModule ds ims gs` extends #8388's `typeImportsModule ds ims` with the defined
globals `gs`, in order. The subprofile is a condition for the canonical text read-back, not Wasm
validation.
-/

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

open Silmaril Silmaril.Wasm

/-- A defined `i32` global, either mutability, initialized by one `i32.const`. -/
def I32ConstGlobal (g : Global) : Prop :=
  g.type.value = .num (.int .i32) ∧ ∃ b, g.init = [.intConst .i32 b]

/-- The production inverse of one global field: `globalSyntax?` succeeds, `parseGlobal?` reads
its tree back, and the tree has the `global` head that `parseFields?` dispatches on. Global
kinds compose with the globals-list read-back by proving this alone. -/
def GlobalInverse (g : Global) : Prop :=
  ∃ y, globalSyntax? g = some y ∧ parseGlobal? y = some g ∧
    ∃ ys, Formats.SExpEncoding.toList? y = some (.atom (.sym "global") :: ys)

/-- Types `ds`, then imports `ims`, then defined globals `gs`, each in order. -/
def typeImportsGlobalsModule (ds : List NumericDecl) (ims : List Import) (gs : List Global) :
    Wasm.Module :=
  { typeImportsModule ds ims with globals := gs }

/-- #8388's subprofile followed by covered defined globals. -/
def NumericTypeImportsGlobals (m : Wasm.Module) : Prop :=
  ∃ ds ims gs, (∀ d ∈ ds, NumericDeclOK d) ∧ (∀ im ∈ ims, NumericImportOK ds.length im) ∧
    (∀ g ∈ gs, I32ConstGlobal g) ∧ m = typeImportsGlobalsModule ds ims gs

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
