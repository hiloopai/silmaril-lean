module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.Module.Defs

@[expose] public section

/-! # Declarative type-definition rules of the target checker

`Validate.checkTypeDefs` (`Module.Defs`) is the executable check of a module's type
section: recursion group by recursion group, member by member. This module states the same
rules as propositions, independently of the checker's control flow:

* `TypeDefOk E stop x s`: the definition `s` at index `x`, in a recursion group that ends at
  `stop`, over the type environment `E`:
  - **bounded**: every type index `s` mentions is below `stop`, so it is in its own group or
    an earlier one;
  - **super**: a declared supertype `y` comes before `x`, exists in `E`, and the composite
    types match (`coreSuperOk`, the 3.0 rules for `func`, `struct` and `array`);
  - **cont**: a continuation type wraps a function type (`ContDefOk`);
  - **ext**: the supertype rules of continuations and descriptor clauses (`SuperExtOk`).
* `GroupsOk E base gs`: the groups `gs`, the first starting at index `base`. Every member of
  each group satisfies `TypeDefOk` at its index, and each group's descriptor clauses satisfy
  `RecGroupDescriptorsOk`.
* `TypeDefsOk gs`: the whole section, over its own environment `TypeEnv.ofGroups gs`.

`TypeDefs.Thms` proves that the checker accepts exactly when these hold
(`checkTypeDefs_ok_iff`). With well-formedness of the environment (`TypeEnv.Wf`, decided by
`checkWf`), it also characterises `checkTypes` (`checkTypes_ok_iff`).

`coreSuperOk` and `E.defSub` stay Boolean: they are the matching relations the existing
rules (`SuperExtOk`) are already stated over. Declarations (`checkDecls`) are not covered
here.
-/

namespace Silmaril.Wasm.Wax.Full.Validate

open Target

/-- The rules for one type definition `s` at index `x`, in a recursion group that ends at
`stop`. -/
structure TypeDefOk (E : TypeEnv) (stop x : Nat) (s : BSubType) : Prop where
  bounded : ∀ y ∈ subIdx s, y < stop
  super : ∀ y, s.supertype = some y →
    y < x ∧ ∃ t, E.types[y]? = some t ∧ coreSuperOk E s t = true
  cont : ContDefOk E.types s
  ext : SuperExtOk E.types E.defSub s

/-- The recursion groups `gs`, the first starting at index `base`: each member at its index,
and each group's descriptor clauses. Structural in `gs`. -/
def GroupsOk (E : TypeEnv) : Nat → List BRecType → Prop
  | _, [] => True
  | base, g :: gs =>
    (∀ i (h : i < g.size), TypeDefOk E (base + g.size) (base + i) g[i].2) ∧
    RecGroupDescriptorsOk base (g.map (·.2)) ∧
    GroupsOk E (base + g.size) gs

/-- A type section's definitions, over the section's own type environment. -/
def TypeDefsOk (gs : List BRecType) : Prop :=
  GroupsOk (TypeEnv.ofGroups gs) 0 gs

end Silmaril.Wasm.Wax.Full.Validate
