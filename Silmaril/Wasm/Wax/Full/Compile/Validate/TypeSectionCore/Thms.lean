module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.TypeSectionCore.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.Module.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.TypeSectionCore

public section

/-! # The type section with declarative supertype matching: equivalences

Both directions, for every input, with no fuel and no side condition:

| Statement | Equivalence |
| --- | --- |
| `typeDefOk_iff_core` | `TypeDefOk E stop x s ↔ TypeDefOkC E stop x s` |
| `groupsOk_iff_core` | `GroupsOk E base gs ↔ GroupsOkC E base gs` |
| `typeSectionOk_iff_core` | `TypeSectionOk gs ↔ TypeSectionOkC gs` |
| `checkTypes_ok_iff_core` | `checkTypes gs = .ok () ↔ TypeSectionOkC gs` |

The first rewrites `superMatch` pointwise with `CoreSuper.coreSuperOk_iff`; the others
follow the recursion of `GroupsOk`, and the last composes `TypeSection.checkTypes_ok_iff`.
Only `TypeSection.Thms` and `CoreSuper.Thms` are used; neither topic is changed. Proofs in
`Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.TypeSectionCore`.
-/

namespace Silmaril.Wasm.Wax.Full.Validate

open Target

theorem typeDefOk_iff_core {E : TypeEnv} {stop x : Nat} {s : BSubType} :
    TypeDefOk E stop x s ↔ TypeDefOkC E stop x s :=
  Proofs.Wasm.Wax.Full.Compile.Validate.TypeSectionCore.typeDefOk_iff_core

theorem groupsOk_iff_core {E : TypeEnv} (base : Nat) (gs : List BRecType) :
    GroupsOk E base gs ↔ GroupsOkC E base gs :=
  Proofs.Wasm.Wax.Full.Compile.Validate.TypeSectionCore.groupsOk_iff_core base gs

theorem typeSectionOk_iff_core (gs : List BRecType) : TypeSectionOk gs ↔ TypeSectionOkC gs :=
  Proofs.Wasm.Wax.Full.Compile.Validate.TypeSectionCore.typeSectionOk_iff_core gs

/-- **The type-section verdict, with declarative supertype matching.** -/
theorem checkTypes_ok_iff_core (gs : List BRecType) :
    checkTypes gs = .ok () ↔ TypeSectionOkC gs :=
  Proofs.Wasm.Wax.Full.Compile.Validate.TypeSectionCore.checkTypes_ok_iff_core gs

end Silmaril.Wasm.Wax.Full.Validate
