module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.TypeDefs.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.SubLaws.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.TypeDefs

public section

/-! # The type-definition checker decides the declarative rules

Both directions, for every input, with no fuel and no side condition:

| Checker | Judgement | Theorem |
| --- | --- | --- |
| `checkTypeDef E stop x s` | `TypeDefOk E stop x s` | `checkTypeDef_ok_iff` |
| `checkMembers E stop x ss` | every `ss[i]` is `TypeDefOk` at `x + i` | `checkMembers_ok_iff` |
| `checkGroups E base gs` | `GroupsOk E base gs` | `checkGroups_ok_iff` |
| `checkTypeDefs gs` | `TypeDefsOk gs` | `checkTypeDefs_ok_iff` |
| `checkTypes gs` | `TypeDefsOk (gs.map eraseRec)` and `(TypeEnv.ofGroups gs).Wf` | `checkTypes_ok_iff` |

The last row is what `checkModule` runs on the type section (`checkCovered`). Proofs in
`Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.TypeDefs`.
-/

namespace Silmaril.Wasm.Wax.Full.Validate

open Target

theorem checkTypeDef_ok_iff {E : TypeEnv} {stop x : Nat} {s : BSubType} :
    checkTypeDef E stop x s = .ok () ↔ TypeDefOk E stop x s :=
  Proofs.Wasm.Wax.Full.Compile.Validate.TypeDefs.checkTypeDef_ok_iff

theorem checkMembers_ok_iff {E : TypeEnv} {stop : Nat} (x : Nat) (ss : List BSubType) :
    checkMembers E stop x ss = .ok () ↔ ∀ i (h : i < ss.length), TypeDefOk E stop (x + i) ss[i] :=
  Proofs.Wasm.Wax.Full.Compile.Validate.TypeDefs.checkMembers_ok_iff x ss

theorem checkGroups_ok_iff {E : TypeEnv} (base : Nat) (gs : List BRecType) :
    checkGroups E base gs = .ok () ↔ GroupsOk E base gs :=
  Proofs.Wasm.Wax.Full.Compile.Validate.TypeDefs.checkGroups_ok_iff base gs

theorem checkTypeDefs_ok_iff {gs : List BRecType} :
    checkTypeDefs gs = .ok () ↔ TypeDefsOk gs :=
  Proofs.Wasm.Wax.Full.Compile.Validate.TypeDefs.checkTypeDefs_ok_iff

theorem checkTypes_ok_iff {gs : List BRecType} :
    checkTypes gs = .ok () ↔ TypeDefsOk (gs.map eraseRec) ∧ (TypeEnv.ofGroups gs).Wf :=
  Proofs.Wasm.Wax.Full.Compile.Validate.TypeDefs.checkTypes_ok_iff

end Silmaril.Wasm.Wax.Full.Validate
