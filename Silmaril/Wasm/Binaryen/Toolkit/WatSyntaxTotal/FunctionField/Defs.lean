module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.MemoryGlobal.Defs

@[expose] public section

/-! # Function fields: the parametric inverse and the composed module

`FuncInverse I f` is the production inverse of one function field in identifier context `I`.
It is a named property, not an assumption: the composition below takes it as an explicit
premise, so a single-field inverse proved later instantiates it directly.

`typeImportsMemoriesGlobalsFuncsModule ds ims ms gs fs` extends #8403's module with the defined
functions `fs`, in order. The subprofile is a condition for the canonical text read-back, not
Wasm validation.
-/

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

open Silmaril Silmaril.Wasm

/-- The production inverse of one function field in context `I`: `functionSyntax? I` succeeds,
`parseFunction?` reads its tree back, and the tree has the `func` head that `parseFields?`
dispatches on. -/
def FuncInverse (I : Text.Core.IdCtx) (f : Func) : Prop :=
  ∃ y, functionSyntax? I f = some y ∧ parseFunction? y = some f ∧
    ∃ ys, Formats.SExpEncoding.toList? y = some (.atom (.sym "func") :: ys)

/-- Types `ds`, imports `ims`, memories `ms`, globals `gs`, then functions `fs`, each in order. -/
def typeImportsMemoriesGlobalsFuncsModule (ds : List NumericDecl) (ims : List Import)
    (ms : List MemoryType) (gs : List Global) (fs : List Func) : Wasm.Module :=
  { typeImportsMemoriesGlobalsModule ds ims ms gs with funcs := fs }

/-- `NumericTypeImportsMemoriesGlobals` followed by functions that are in the renderer profile
(`FuncOK`) and whose production inverse holds in the module's own context (`FuncInverse`). Both
function conditions are explicit membership conditions of the subprofile. -/
def TypeImportsMemoriesGlobalsFuncs (m : Wasm.Module) : Prop :=
  ∃ ds ims ms gs fs, (∀ d ∈ ds, NumericDeclOK d) ∧
    (∀ im ∈ ims, NumericImportOK ds.length im) ∧ (∀ mt ∈ ms, mt.address = .i32) ∧
    (∀ g ∈ gs, I32ConstGlobal g) ∧ m = typeImportsMemoriesGlobalsFuncsModule ds ims ms gs fs ∧
    ∀ f ∈ fs, FuncOK m f ∧ FuncInverse (moduleContextAll m) f

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
