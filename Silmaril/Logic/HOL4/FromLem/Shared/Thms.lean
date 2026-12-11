module

public import Silmaril.Logic.HOL4.FromLem.Shared.Rooms
import Silmaril.Proofs.Logic.HOL4.FromLem.Shared.Consequence

/-! # Consequence and simultaneous realization of checked Lem histories -/

public section
namespace Silmaril.Logic.HOL4.FromLem.Shared
open Lem
open Lem.ToHOL.Shared (Site Goal entries goalSite)
open Lem.ToHOL.Shared.Schema (width)
open Development (linked InstallPolicy Contract)
open Development.Target (permitted)
open Lem.Standard.VerifiedTargets (Imports restore)

variable {O : TypeOps} {B : Library O} {S : Signature O}
variable {t reg w fs} {b : Elaboration.Build t reg w fs} (P : InstallPolicy) (C : Contract w.frag)
  (L : Scope b B S) (V : Parameters B (width (entries b)))
  (sep : B.Separated) (inj : Function.Injective (fun k => (L k).key))

include sep inj in
/-- Arbitrary schema premises, universally interpreted with one permitted
primitive table. Each target component satisfies every native equation. -/
theorem entails_iff (ps : Set (Goal b)) (q : Goal b) :
    (Development.plain.room (linked b P C)).Entails ((fun i => i.val.sentence) '' ps) q.val.sentence ↔
      (jointRoom P C L V).Entails (conclusion L V '' ps) (conclusion L V q) := by
  have h := (corridor P C L V).entails_map_iff (expansive P C L V sep inj) (goalSite b '' ps) (goalSite b q)
  erw [Set.image_image] at h
  exact (Proofs.claims P C ps q).trans h

include V sep inj in
/-- An arbitrary fitting model need not contain all counterexamples.
Varying the carriers while keeping the input fixed gives an exact test. -/
theorem input_iff (I : Core.Interpretation (Imports b.files.extension))
    (ok : permitted P b.files.extension C I) (q : Goal b) :
    (∀ N, Fits L (restore b.files.extension I) N → ∀ σ,
      (room S).Sat (.mk N) (sentence L (goalSite b q) σ)) ↔
        q.val.sentence.holds (restore b.files.extension I) := by
  let A := project P C L V sep inj I ok
  exact ⟨fun h => (ToHOL.Shared.goal_iff _ _ q).mp ((A.holds_iff _).mp (fun δ => h _ (A.fits δ) _)),
    fun h N fit σ => preserves_goal L N A.read fit q h σ⟩

include V sep inj in
/-- Arbitrary premises in the native room. Their instances must hold
across all fitting models of the *same* input before testing the conclusion. -/
theorem native_entails_iff (ps : Set (Goal b)) (q : Goal b) :
    (Development.plain.room (linked b P C)).Entails ((fun i => i.val.sentence) '' ps) q.val.sentence ↔
      ∀ I, permitted P b.files.extension C I →
        (∀ i ∈ ps, ∀ N, Fits L (restore b.files.extension I) N → ∀ σ,
          (room S).Sat (.mk N) (sentence L (goalSite b i) σ)) →
        ∀ N, Fits L (restore b.files.extension I) N → ∀ σ,
          (room S).Sat (.mk N) (sentence L (goalSite b q) σ) := by
  rw [ToHOL.Shared.inputs_iff]
  refine forall_congr' fun I => forall_congr' fun ok => ?_
  simp only [input_iff P C L V sep inj I ok]

include sep inj in
/-- Borrow from the unrestricted native room. No primitive contracts are
required of the prover when only equation and premise instances are used. -/
theorem reflect (ps : Set (Goal b)) (q : Goal b)
    (h : (room S).Entails ((presentation L).axioms ∪ instances L (goalSite b '' ps)) (conclusion L V q)) :
    (Development.plain.room (linked b P C)).Entails ((fun i => i.val.sentence) '' ps) q.val.sentence :=
  Proofs.reflect P C L V sep inj ps q h

include sep inj in
theorem of_proves (ps : Set (Goal b)) (q : Goal b) (H : List (Sentence S))
    (hyps : ∀ p ∈ H, p ∈ (presentation L).axioms ∪ instances L (goalSite b '' ps))
    (proof : HOL.Proves HOL.emptyBound (H.map fun p => p.lower.tm) (conclusion L V q).lower.tm) :
    (Development.plain.room (linked b P C)).Entails ((fun i => i.val.sentence) '' ps) q.val.sentence :=
  reflect P C L V sep inj ps q fun N h => proves_sound proof N (fun p hp => h p (hyps p hp))

variable {P C} (X : (linked b P C).Model)

/-- With ground premises, source consequence transfers in every
individual fitting model, even at polymorphic conclusions. -/
theorem entails_at {N : Model S} (fit : Fits L X.val N) (ps : Set (Goal b)) (q : Goal b)
    (mono : ∀ i ∈ ps, i.val.sentence.params = 0)
    (valid : (Development.plain.room (linked b P C)).Entails ((fun i => i.val.sentence) '' ps) q.val.sentence)
    (sat : ∀ i ∈ ps, ∃ σ, (room S).Sat (.mk N) (sentence L (goalSite b i) σ))
    (τ : Fin q.val.sentence.params → Ty O 0) :
    (room S).Sat (.mk N) (sentence L (goalSite b q) τ) := by
  apply preserves_goal L N X fit q (valid X ?_) τ
  rintro _ ⟨i, hi, rfl⟩
  exact (sat i hi).elim fun σ h => (ground_iff L N X fit i (mono i hi) σ).mp h

include sep inj in
/-- Every true schema holds at every substitution. Every false schema
has a failing substitution in the *same* native model. This is existence
of witnesses, not a decision procedure for truth or a surjection onto types. -/
theorem simultaneous (W : Parameters B (capacity b)) :
    ∃ N, Fits L X.val N ∧ Represents L X.val N ∧ ∀ i : Site b,
      ((∀ σ, (room S).Sat (.mk N) (sentence L i σ)) ↔ Lem.ToHOL.family.holds X.val i.val.2.source) :=
  Proofs.simultaneous L sep inj X W

/-- No restriction on the shape of a successful Build. The generated
signature depends only on the used identities and the operator vocabulary. -/
theorem generated [DecidableEq (Seen b)] (W : Family.Vocabulary (capacity b)) :
    ∃ N, Fits (allocate b W.lib) X.val N ∧ Represents (allocate b W.lib) X.val N ∧ ∀ i : Site b,
      ((∀ σ, (room (signature b W.lib)).Sat (.mk N) (sentence (allocate b W.lib) i σ)) ↔
        Lem.ToHOL.family.holds X.val i.val.2.source) :=
  simultaneous (allocate b W.lib) W.separated (allocate_inj b W.lib) X W.parameters

/-- With the Standard linker's pinned policy, validity in the joint
room is exactly truth in the designated runtime. -/
theorem adapted_iff {r I js} (d : Elaboration.DevelopmentWith r I js)
    (L : Scope d B S) (V : Parameters B (width (entries d)))
    (sep : B.Separated) (inj : Function.Injective (fun k => (L k).key)) (q : Goal d) :
    (jointRoom Development.pinned (Development.fixed _) L V).Entails ∅ (conclusion L V q) ↔
      q.val.sentence.holds (Development.runtime d.world) := by
  have h := entails_iff Development.pinned (Development.fixed _) L V sep inj ∅ q
  erw [Set.image_empty, Set.image_empty] at h
  exact h.symm.trans (Development.adapted_sentence d _)

end Silmaril.Logic.HOL4.FromLem.Shared
