module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Defs

@[expose] public section

/-! # Type-only modules with an ordered list of numeric function types

`numericTypesModule ds` has one field per declaration in `ds`, in order. Each declaration is a
standalone `numericType`: a singleton final recursive group with no supertypes and one function
type. Recursion groups with several members, and subtyping, are not admitted.
-/

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

open Silmaril Silmaril.Wasm

/-- A function type declaration, as its parameter and result lists. -/
abbrev NumericDecl := List ValType × List ValType

/-- The module whose fields are the declarations `ds`, in order, and nothing else. -/
def numericTypesModule (ds : List NumericDecl) : Wasm.Module where
  types := ds.map fun d => numericType d.1 d.2

/-- A declaration covered by the canonical type parser inverse: `NumVal` parameters and results
(per value type) and `u32` list lengths. -/
def NumericDeclOK (d : NumericDecl) : Prop :=
  (∀ t ∈ d.1, NumVal t) ∧ (∀ t ∈ d.2, NumVal t) ∧ d.1.length < 2 ^ 32 ∧ d.2.length < 2 ^ 32

/-- Type-only modules made of an ordered, possibly empty, list of covered declarations. -/
def NumericTypeList (m : Wasm.Module) : Prop :=
  ∃ ds, (∀ d ∈ ds, NumericDeclOK d) ∧ m = numericTypesModule ds

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
