module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.CoreSuper.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.CoreSuper

public section

/-! # Core supertype matching: the checker decides the declarative rule

Both directions, for every type environment and every pair of definitions, with no fuel and
no side condition:

| Checker | Judgement | Theorem |
| --- | --- | --- |
| `fieldSub E f g` | `FieldSubOk E f g` | `fieldSub_iff` |
| `coreSuperOk E s t` | `CoreSuperOk E s t` | `coreSuperOk_iff` |

`coreSuperOk` is the Boolean the type-definition rules (`checkTypeDef`, and `TypeDefOk`'s
supertype field) ask of a declared supertype, so `coreSuperOk_iff` turns that field into a
proposition. Proofs in `Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.CoreSuper`.
-/

namespace Silmaril.Wasm.Wax.Full.Validate

open Target

theorem fieldSub_iff {E : TypeEnv} {f g : BFieldType} :
    fieldSub E f g = true ↔ FieldSubOk E f g :=
  Proofs.Wasm.Wax.Full.Compile.Validate.CoreSuper.fieldSub_iff

theorem coreSuperOk_iff {E : TypeEnv} {s t : BSubType} :
    coreSuperOk E s t = true ↔ CoreSuperOk E s t :=
  Proofs.Wasm.Wax.Full.Compile.Validate.CoreSuper.coreSuperOk_iff

end Silmaril.Wasm.Wax.Full.Validate
