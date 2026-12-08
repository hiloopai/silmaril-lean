module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.TypeSection.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.TypeSection

public section

/-! # The type-section checker decides `TypeSectionOk`

Each layer of `checkTypes` is characterized by its declarative counterpart (`Defs`):

* `checkTypeDef_ok_iff`: one definition, `TypeDefOk`;
* `checkMembers_ok_iff`: the members of a recursion group;
* `checkGroups_ok_iff`: the recursion groups, `GroupsOk`;
* `checkTypes_ok_iff`: the type section, `TypeSectionOk`. The run-time `checkWf` never
  rejects (`checkTypes_eq_checkTypeDefs`).

Only the type section is characterized here; `checkDecls` (imports, declarations,
segments, exports, start) stays an executable check.
-/

namespace Silmaril.Wasm.Wax.Full.Validate

open Target

theorem checkTypeDef_ok_iff {E : TypeEnv} {stop x : Nat} {s : BSubType} :
    checkTypeDef E stop x s = .ok () ↔ TypeDefOk E stop x s :=
  Proofs.Wasm.Wax.Full.Compile.Validate.checkTypeDef_ok_iff

theorem checkMembers_ok_iff {E : TypeEnv} {stop x : Nat} {ss : List BSubType} :
    checkMembers E stop x ss = .ok () ↔ ∀ j (h : j < ss.length), TypeDefOk E stop (x + j) ss[j] :=
  Proofs.Wasm.Wax.Full.Compile.Validate.checkMembers_ok_iff

theorem checkGroups_ok_iff {E : TypeEnv} {base : Nat} {gs : List BRecType} :
    checkGroups E base gs = .ok () ↔ GroupsOk E base gs :=
  Proofs.Wasm.Wax.Full.Compile.Validate.checkGroups_ok_iff

/-- **The type section, declaratively.** -/
theorem checkTypes_ok_iff (gs : List BRecType) : checkTypes gs = .ok () ↔ TypeSectionOk gs :=
  Proofs.Wasm.Wax.Full.Compile.Validate.checkTypes_ok_iff gs

end Silmaril.Wasm.Wax.Full.Validate
