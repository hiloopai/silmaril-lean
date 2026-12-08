module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.TypeSection.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.CoreSuper.Defs

@[expose] public section

/-! # The type section with declarative supertype matching

`TypeSection`'s `TypeDefOk` states supertype matching with the executable `coreSuperOk`.
Here the same judgements are restated with its declarative counterpart `CoreSuperOk`
(`CoreSuper`), field for field otherwise:

* `TypeDefOkC E stop x s`: `TypeDefOk` with `superMatch` stated by `CoreSuperOk E s t`;
* `GroupsOkC E base gs`: `GroupsOk` over `TypeDefOkC`, by the same structural recursion;
* `TypeSectionOkC gs`: `TypeSectionOk` over `GroupsOkC`.

The value subtyping `E.valSub` (inside `CoreSuperOk`) and the defined-type subtyping
`E.defSub` (in `SuperExtOk`) are unchanged: they are the subtyping relations themselves, and
stay Boolean. `TypeSectionCore.Thms` proves each new judgement equivalent to the old one and
the type-section verdict `checkTypes` equivalent to `TypeSectionOkC`.
-/

namespace Silmaril.Wasm.Wax.Full.Validate

open Target

/-- `TypeDefOk`, with the composite types of a definition and its supertype matched by the
declarative `CoreSuperOk`. -/
structure TypeDefOkC (E : TypeEnv) (stop x : Nat) (s : BSubType) : Prop where
  /-- Every type index the definition mentions is in its group or an earlier one. -/
  refsInScope : ∀ y ∈ subIdx s, y < stop
  /-- The supertype comes earlier. -/
  superBefore : ∀ y, s.supertype = some y → y < x
  /-- The supertype is defined, and the composite types match (`CoreSuperOk`). -/
  superMatch : ∀ y, s.supertype = some y → ∃ t, E.types[y]? = some t ∧ CoreSuperOk E s t
  /-- A `cont` type wraps a function type. -/
  cont : ContDefOk E.types s
  /-- The supertype rules of continuations and descriptors. -/
  superExt : SuperExtOk E.types E.defSub s

/-- `GroupsOk` over `TypeDefOkC`. -/
def GroupsOkC (E : TypeEnv) : Nat → List BRecType → Prop
  | _, [] => True
  | base, g :: gs =>
    (∀ j (h : j < g.size), TypeDefOkC E (base + g.size) (base + j) g[j].2) ∧
      RecGroupDescriptorsOk base (g.map (·.2)) ∧ GroupsOkC E (base + g.size) gs

/-- `TypeSectionOk` over `GroupsOkC`. -/
def TypeSectionOkC (gs : List BRecType) : Prop :=
  GroupsOkC (TypeEnv.ofGroups gs) 0 (gs.map eraseRec)

end Silmaril.Wasm.Wax.Full.Validate
