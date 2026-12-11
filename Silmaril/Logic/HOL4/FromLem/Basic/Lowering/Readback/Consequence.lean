module

public import Silmaril.Logic.HOL4.FromLem.Basic.Lowering.Readback.Linked
import Silmaril.Proofs.Logic.HOL4.FromLem.Basic.Lowering.Readback

public section

/-! # Native HOL4 consequence for checked clients of Basic_classes -/

namespace Silmaril.Logic.HOL4.FromLem.Basic.Lowering.Readback

open Lem
open Lem.Standard.VerifiedTargets.Emitted (Fields)

variable {ss : Elaboration.Sources} {d : Lem.Standard.Linked .hol ss}
  {O : TypeOps} {L : Library O}

/-- No consistency or leaf obligations remain for the supported vocabulary.
All readbacks, even in a larger development, can use the *same* model. -/
theorem Wrapper.witness (u : Wrapper d) (sep : L.Separated) :
    ∃ K : KernelModel O, (∀ p ∈ theory L, (kernelRoom O).Sat (.mk K) p) ∧
      ∀ {k} (q : Shallow.NamedClaim d.development k) rs xs
        (r : ReadClaim Client.plan L (Source.functionDecl L).target q rs xs),
        r.native.closed (K.restrict _) = q.claim.run :=
  Proofs.Logic.HOL4.FromLem.Basic.Lowering.Readback.witness u sep

variable {u : Wrapper d} {call v : Bool} {xs : Fields} (r : Observation L u call v xs)

/-- The result is derived from the shape of the decoded term. -/
theorem Observation.result (sep : L.Separated) : r.source.claim.run = v :=
  Proofs.Logic.HOL4.FromLem.Basic.Lowering.Readback.result r sep

/-- The native answer, including a negative answer, holds in each model
of the three equations. Separation is needed only for a joint witness. -/
theorem Observation.kernel (K : KernelModel O) (adm : ∀ p ∈ theory L, (kernelRoom O).Sat (.mk K) p)
    (ν : @HOL.FreeEnv _ K.families.toHOL) :
    letI := K.families.toHOL
    letI := K.terms
    HOL.Eval HOL.emptyBound ν HOL.emptyBoundEnv r.read.native.lower.tm .boolTy v := by
  rw [r.shape]
  exact ((native L call v).eval_lower_iff K ν _ _).mpr
    (Proofs.Logic.HOL4.FromLem.Basic.Lowering.Readback.native_value K adm call v)

/-- For these four shapes the three equations suffice in *every*
kernel model. A false claim also gives a failure of entailment. -/
theorem Observation.entails (sep : L.Separated) :
    (kernelRoom O).Entails (theory L) r.read.native.lower ↔ r.source.Holds :=
  Proofs.Logic.HOL4.FromLem.Basic.Lowering.Readback.entails r sep

/-- Comparison of consequences in the native theory and in the
source institution with Standard's pinned primitive interpretations. -/
theorem Observation.linked_iff (sep : L.Separated) :
    (kernelRoom O).Entails (theory L) r.read.native.lower ↔
      (Development.plain.room d.signature).Entails ∅ (Development.assertion r.source.claim) :=
  (r.entails sep).trans (Development.native_iff r.source).2

/-- Compose with the existing model-expansive Lem-to-HOL4 comorphism. -/
theorem Observation.family_iff (sep : L.Separated) (V : Family.Supply) :
    (kernelRoom O).Entails (theory L) r.read.native.lower ↔
      ((Development.hol4 V).I.obj d.signature).Entails ∅ (Family.sentence V (Development.assertion r.source.claim)) := by
  have h := Development.hol4_entails d.signature ∅ (Development.assertion r.source.claim) V
  erw [Set.image_empty] at h
  exact (r.linked_iff sep).trans h

end Silmaril.Logic.HOL4.FromLem.Basic.Lowering.Readback
