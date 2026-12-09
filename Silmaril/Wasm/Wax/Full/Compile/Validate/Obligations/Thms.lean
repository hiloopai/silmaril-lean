module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.Obligations.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.SubLaws
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.TypeWf
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.Canon

public section

/-! # Consequences of the stated obligations -/

namespace Silmaril.Wasm.Wax.Full.Validate

open Target

/-- With `Task.typeDefsWf`, the run-time `checkWf` in `checkTypes` never rejects: the
type section check is exactly the definition check. -/
theorem checkTypes_eq_of_typeDefsWf (T : Task.typeDefsWf) (gs : List BRecType) :
    checkTypes gs = checkTypeDefs (gs.map eraseRec) := by
  unfold checkTypes
  cases h : checkTypeDefs (gs.map eraseRec) with
  | error e => rfl
  | ok u =>
    cases u
    have hw := (_root_.Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.TypeEnv.checkWf_iff).mpr
      (T gs h)
    simp [hw, bind, Except.bind, pure, Except.pure]

/-- **Proved fields of `Wf`.** Accepted type definitions give every type a canonical
class, declare supertypes earlier, and give supertypes the same kind. -/
theorem typeDefs_wf_parts {gs : List BRecType} (h : checkTypeDefs (gs.map eraseRec) = .ok ()) :
    (TypeEnv.ofGroups gs).canon.size = (TypeEnv.ofGroups gs).types.size ∧
    (∀ x s, (TypeEnv.ofGroups gs).sup? x = some s → s < x) ∧
    (∀ x s, (TypeEnv.ofGroups gs).sup? x = some s →
      (TypeEnv.ofGroups gs).kindOf s = (TypeEnv.ofGroups gs).kindOf x) :=
  Proofs.Wasm.Wax.Full.Compile.Validate.typeDefs_wf_parts h

/-- `Task.typeDefsWf` reduces to the coherence of the canonical classes. -/
theorem typeDefsWf_of_canonCoherent (T : Task.canonCoherent) : Task.typeDefsWf := by
  intro gs h
  obtain ⟨h₁, h₂, h₃⟩ := typeDefs_wf_parts h
  exact ⟨h₁, h₂, h₃, T gs h⟩

/-- Coherence holds: `canonTable` gives equivalent types the same kind and equivalent
supertypes. -/
theorem canonCoherent_holds : Task.canonCoherent :=
  fun _ h => Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.canon_coherent h

/-- **Accepted type definitions form a well-formed type environment.** -/
theorem typeDefsWf_holds : Task.typeDefsWf := typeDefsWf_of_canonCoherent canonCoherent_holds

/-- The run-time `checkWf` in `checkTypes` never rejects: the type section check is exactly
the definition check. -/
theorem checkTypes_eq_checkTypeDefs (gs : List BRecType) :
    checkTypes gs = checkTypeDefs (gs.map eraseRec) :=
  checkTypes_eq_of_typeDefsWf typeDefsWf_holds gs

end Silmaril.Wasm.Wax.Full.Validate
