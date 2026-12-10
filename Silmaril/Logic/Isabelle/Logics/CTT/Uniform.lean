module

public import Silmaril.Logic.Isabelle.Logics.CTT.Domain
public import Silmaril.Logic.Isabelle.Logics.CTT.Presentation
import Silmaril.Proofs.Logic.Isabelle.Logics.CTT.Domain

@[expose] public section

namespace Silmaril.Logic.Isabelle.Logics.CTT.Uniform

open CategoryTheory Institution
universe u

variable (D : Domain) (red : Bool)

def inclusion (w : Bool) : (system D w red).Hom (CTT.system w red) where
  f := id
  rule := id
  map_instance _ _ _ h := by rw [List.map_id]; exact h.1

theorem presentation_le (w : Bool) : presentation D w red ≤ CTT.presentation w red :=
  Ground.axioms_le (inclusion D red w) (fun _ => rfl)

def annotateRules : (system D false red).Hom (system D true red) where
  f := restore D
  rule := id
  map_instance _ _ _ h := by
    exact ⟨Proofs.Logic.Isabelle.Logics.CTT.Uniform.restore_step D h.1 h.2,
      Proofs.Logic.Isabelle.Logics.CTT.Uniform.restore_permits D h.1 h.2⟩

def eraseRules : (system D true red).Hom (system D false red) where
  f := Judgment.erase
  rule := id
  map_instance r ps j h := by
    exact ⟨(erasure red).map_instance r ps j h.1,
      Proofs.Logic.Isabelle.Logics.CTT.Uniform.erase_permits D h.1 h.2⟩

@[simp] theorem erase_restore (j : Judgment false) : (restore D j).erase = j :=
  Proofs.Logic.Isabelle.Logics.CTT.Uniform.erase_restore D j

theorem trees_iff (H : List (Judgment false)) (j : Judgment false) :
    (system D false red).derives H j ↔
      (system D true red).derives (H.map (restore D)) (restore D j) := by
  refine ⟨(annotateRules D red).derives, fun h => ?_⟩
  simpa [eraseRules, Function.comp_def] using (eraseRules D red).derives h

/-- Proof reflection holds for any global hypotheses when the abstraction
domain is fixed throughout the derivation. -/
theorem proves_iff (H : List (Judgment false)) (j : Judgment false) :
    proves D false red H j ↔ proves D true red (H.map (restore D)) (restore D j) :=
  (Ground.derives_iff ..).symm.trans ((trees_iff D red H j).trans (Ground.derives_iff ..))

theorem annotated_proof {H : List (Judgment false)} {j : Judgment false}
    (h : proves D false red H j) : CTT.proves true red (H.map (restore D)) (restore D j) := by
  have t := (inclusion D red true).derives ((trees_iff D red H j).1 ((Ground.derives_iff ..).2 h))
  exact (CTT.derives_iff ..).1 (by simpa [inclusion] using t)

def sat (m : Unit) (j : Judgment false) := Sets.sat.{u} m (restore D j)

theorem locallySound : (system D false red).LocallySound (sat.{u} D) := by
  intro m r ps j h g
  exact sets_sound red m _ _ _ ((annotateRules D red).map_instance r ps j h).1
    (by rintro _ hx; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx; exact g i hi)

noncomputable def model :=
  Ground.expand.{u} (system D false red) (code false) (Ground.theoryOf (locallySound.{u} D red) ())

theorem model_iff (j : Judgment false) :
    ((rooms.{u} (presentation D false red)).obj Ground.signature).Sat (model D red) (sentence j) ↔
      Sets.sat.{u} () (restore D j) :=
  Ground.concrete_iff _ (locallySound D red) () j

theorem no_empty (a : Term false) : ¬ proves D false red [] (.elem [] a .empty) :=
  fun h => CTT.no_empty red (annotate D a) (annotated_proof D red h)

/-- The restriction is strict even with all three simplification rules active. -/
theorem proper : presentation D false true < CTT.axioms := by
  refine lt_of_le_of_ne (presentation_le D true false) (fun e => no_empty D true .zero ?_)
  unfold proves
  rw [e]; exact empty_inhabited

/-- Pull a closed unannotated theory back along erasure. -/
def liftTheory (X : Syntactic.Theory (Ground.nativeER (system D false red))) :
    Syntactic.Theory (Ground.nativeER (system D true red)) where
  sentences := Judgment.erase ⁻¹' X.sentences
  closed _ h := by
    obtain ⟨H, hH, g⟩ := h
    exact X.closed _ ⟨H.map Judgment.erase, by simp; exact hH, (eraseRules D red).derives g⟩

def sentenceEmbedding : Judgment false ↪ Pure.Sentence Ground.signature :=
  ⟨fun j => sentence (restore D j), fun _ _ e =>
    by simpa using congrArg Judgment.erase (Ground.sentence_injective (code true) e)⟩

theorem liftTheory_iff (X : Syntactic.Theory (Ground.nativeER (system D false red)))
    (j : Judgment false) : restore D j ∈ (liftTheory D red X).sentences ↔ j ∈ X.sentences := by
  change (restore D j).erase ∈ X.sentences ↔ _
  rw [erase_restore]

theorem liftTheory_injective : Function.Injective (liftTheory D red) := by
  intro X Y h
  refine Syntactic.Theory.ext (Set.ext fun j => ?_)
  exact (liftTheory_iff D red X j).symm.trans (h ▸ liftTheory_iff D red Y j)

noncomputable def modelEmbedding :
    ULift.{u + 1} (Syntactic.Theory (Ground.nativeER (system D false red))) ↪
      ((rooms.{u} (presentation D true red)).obj Ground.signature).Mod :=
  Function.Embedding.trans
    ⟨fun X => ULift.up (liftTheory D red X.down),
      fun _ _ e => ULift.ext (liftTheory_injective D red (congrArg ULift.down e))⟩
    (Ground.modelEmbedding (system D true red) (code true))

/-- The annotated image of source judgments and of source closed theories. -/
noncomputable abbrev image :=
  Syntactic.oneSignature (Image.room ((rooms.{u} (presentation D true red)).obj Ground.signature)
    (Set.range (sentenceEmbedding D)) (Set.range (modelEmbedding.{u} D red)))

/-- A two-sided comparison between the restricted *unfolded* institutions. -/
noncomputable def fragmentIso :
    Ground.fragment.{u} (system D false red) (code false) ≅ image.{u} D red :=
  (Ground.fragmentIso (system D false red) (code false)).symm.trans
    (Syntactic.roomsToInstitutions.mapIso
      (Image.iso (R := (rooms.{u} (presentation D true red)).obj Ground.signature)
        (fun (X : ULift.{u + 1} (Syntactic.Theory (Ground.nativeER (system D false red)))) j =>
          j ∈ X.down.sentences)
        (sentenceEmbedding D) (modelEmbedding D red)
        (fun X j => (Ground.sat_expand_iff _ (code true) (liftTheory D red X.down)
          (restore D j)).trans (liftTheory_iff D red X.down j))))

end Silmaril.Logic.Isabelle.Logics.CTT.Uniform
