module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.Module.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.SubLaws.Defs

@[expose] public section

/-! # T5's open proof obligations, stated

These are T5's open obligations, as the repository's `Task` convention asks. Each is a
proposition, not an assumption: nothing on `main` depends on one being true. A theorem
that uses one takes it as a hypothesis.

* `Task.typeDefsWf`: type definitions that pass their checks form a well-formed type
  environment. It is proved in `Obligations.Thms` (`typeDefsWf_holds`): three fields by
  `typeDefs_wf_parts`, and coherence (`Task.canonCoherent`) by `canonCoherent_holds`.
  So the run-time `checkWf` in `checkTypes` never rejects (`checkTypes_eq_checkTypeDefs`).
* The metadata byte-offset obligation is `Task.metadataReadback`. It is stated and proved
  (`metadataReadback`) in `Validate/MetadataJoin`, beside the decoder interface it
  mentions, so that the validator does not import the decoder.
-/

namespace Silmaril.Wasm.Wax.Full.Validate

open Target

/-- Type definitions that `checkTypeDefs` accepts form a well-formed environment. This
should follow from how `canonTable` builds its keys (kind and canonical supertype class
are part of the key). -/
def Task.typeDefsWf : Prop :=
  ∀ gs : List BRecType, checkTypeDefs (gs.map eraseRec) = .ok () → (TypeEnv.ofGroups gs).Wf

/-- Coherence of the canonical classes of accepted type definitions: equivalent types have
the same kind and equivalent supertypes. It is the fourth field of `Task.typeDefsWf`. It
is about `canonTable`'s keys: a key holds the kind and the canonical class of the
supertype. -/
def Task.canonCoherent : Prop :=
  ∀ gs : List BRecType, checkTypeDefs (gs.map eraseRec) = .ok () →
    ∀ x y, (TypeEnv.ofGroups gs).eqv x y = true →
      (TypeEnv.ofGroups gs).kindOf x = (TypeEnv.ofGroups gs).kindOf y ∧
      (TypeEnv.ofGroups gs).supEqv ((TypeEnv.ofGroups gs).sup? x)
        ((TypeEnv.ofGroups gs).sup? y) = true

end Silmaril.Wasm.Wax.Full.Validate
