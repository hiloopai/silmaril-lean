module

public import Silmaril.Logic.HOL4.FromLem.Basic.Lowering.Readback.Combined
import Silmaril.Proofs.Logic.HOL4.FromLem.Basic.Lowering.Readback

public section

/-! # Native HOL4 consequence for checked clients of Basic_classes -/

namespace Silmaril.Logic.HOL4.FromLem.Basic.Lowering.Readback

open Lem
open Lem.Standard.VerifiedTargets.Emitted (Fields)

variable {ss : Elaboration.Sources} {d : Lem.Standard.Linked .hol ss}
  {O : TypeOps} {L : Library O}

/-- All four exports at all instances and all matching readbacks in one kernel interpretation. -/
theorem Comparisons.witness (c : Comparisons d) (sep : L.Separated) :
    ∃ K : KernelModel O, (∀ t ∈ theory L ∪ c.combinedTheory L, (kernelRoom O).Sat (.mk K) t) ∧
      (∀ i, (c.exports L i).Realizes K) ∧
      (∀ (p : Mapping.Plan), (∀ r ∈ p.val, ∃ i, r = (c.exports L i).route) →
        ∀ S k (q : Shallow.NamedClaim d.development k) rs xs (r : ReadClaim p L S q rs xs),
          r.native.closed (K.restrict S) = q.claim.run) :=
  Proofs.Logic.HOL4.FromLem.Basic.Lowering.Readback.comparisons_witness c sep

/-- The joint call holds in *every* model of the five ground sentences.
No choice of coordinates for the product carrier is assumed. -/
theorem Comparisons.entails_together (c : Comparisons d) :
    (kernelRoom O).Entails (c.combinedTheory L) (c.together L).lower :=
  fun K h => (sat_lower K.as _).mpr (Proofs.Logic.HOL4.FromLem.Basic.Lowering.Readback.together_value c K.as h)

/-- The same model witnesses consistency and transfers the answer to
the actual linked claim. Both premises on the term come from `readTogether?`. -/
theorem Comparisons.source_together (c : Comparisons d) (sep : L.Separated)
    {k} {q : Shallow.NamedClaim d.development k} {xs : Fields}
    (r : ReadClaim plan L (c.signature L) q c.refs xs) (shape : r.native = c.together L) : q.Holds := by
  obtain ⟨K, h, _, read⟩ := c.witness sep
  have ht := c.entails_together (.mk K) (fun t adm => h t (.inr adm))
  exact (read plan (c.routes L) _ _ q _ _ r).symm.trans ((sat_lower K _).mp (shape ▸ ht))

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
