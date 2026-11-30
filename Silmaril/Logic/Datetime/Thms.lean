module

public import Silmaril.Logic.Datetime.Defs
public import Silmaril.Logic.Institution.SetSentences.Defs
import Silmaril.Proofs.Logic.Datetime.Composition

@[expose] public section

namespace Silmaril.Logic.Datetime

open CategoryTheory Silmaril.Logic.Institution

variable {S T U : Signature} {Instant Local Offset : Type}

@[simp] theorem ZoneRef.map_id (zone : ZoneRef S Offset) : zone.map (𝟙 S) = zone := by
  cases zone <;> rfl

theorem ZoneRef.map_comp (f : S ⟶ T) (g : T ⟶ U) (zone : ZoneRef S Offset) :
    zone.map (f ≫ g) = (zone.map f).map g := by cases zone <;> rfl

@[simp] theorem Model.reduct_id (M : Model S Instant Local Offset) : M.reduct (𝟙 S) = M :=
  Proofs.Logic.Datetime.reduct_id M

theorem Model.reduct_comp (f : S ⟶ T) (g : T ⟶ U) (M : Model U Instant Local Offset) :
    M.reduct (f ≫ g) = (M.reduct g).reduct f := Proofs.Logic.Datetime.reduct_comp f g M

theorem ZoneSemantics.candidates_subset_covered (Z : ZoneSemantics Instant Local) (wall : Local) :
    Z.candidates wall ⊆ Z.instantCovered := fun _ h => Z.covered_of_localAt h

theorem ZoneSemantics.not_mustResolve_of_empty (Z : ZoneSemantics Instant Local) (wall : Local)
    (allowed : Set Instant) (h : Z.candidates wall = ∅) : ¬ Z.MustResolve wall allowed := by
  rintro ⟨⟨instant, hi⟩, _⟩
  rw [h] at hi
  exact hi

theorem ZoneSemantics.mustResolve_singleton_iff (Z : ZoneSemantics Instant Local) (wall : Local)
    (i : Instant) : Z.MustResolve wall {i} ↔ Z.candidates wall = {i} :=
  Proofs.Logic.Datetime.mustResolve_singleton_iff Z wall i

@[simp] theorem translate_id (φ : Sentence S Instant Local Offset) :
    (corridor Instant Local Offset (𝟙 S)).sen φ = φ := Proofs.Logic.Datetime.translate_id φ

theorem translate_comp (f : S ⟶ T) (g : T ⟶ U) (φ : Sentence S Instant Local Offset) :
    (corridor Instant Local Offset (f ≫ g)).sen φ =
      (corridor Instant Local Offset g).sen ((corridor Instant Local Offset f).sen φ) :=
  Proofs.Logic.Datetime.translate_comp f g φ

/-- Translation preserves and reflects satisfaction in the exact reduct. -/
theorem satisfaction (f : S ⟶ T) (M : Model T Instant Local Offset)
    (φ : Sentence S Instant Local Offset) :
    (room Instant Local Offset T).Sat (Discrete.mk M) ((corridor Instant Local Offset f).sen φ) ↔
      (room Instant Local Offset S).Sat (Discrete.mk (M.reduct f)) φ :=
  (corridor Instant Local Offset f).sat (Discrete.mk M) φ

theorem corridor_id (Instant Local Offset : Type) (S : Signature) :
    corridor Instant Local Offset (𝟙 S) = 𝟙 (room Instant Local Offset S) :=
  Proofs.Logic.Datetime.corridor_id Instant Local Offset S

theorem corridor_comp (Instant Local Offset : Type) (f : S ⟶ T) (g : T ⟶ U) :
    corridor Instant Local Offset (f ≫ g) =
      corridor Instant Local Offset f ≫ corridor Instant Local Offset g :=
  Proofs.Logic.Datetime.corridor_comp Instant Local Offset f g

/-- The datetime institution, with discrete model categories and exact reducts. -/
def institution (Instant Local Offset : Type) : Signature ⥤ Room.{0, 0, 0} where
  obj := room Instant Local Offset
  map := corridor Instant Local Offset
  map_id := corridor_id Instant Local Offset
  map_comp := corridor_comp Instant Local Offset

/-- Sentence families express claims on many inputs, such as totality on a stated domain. -/
def setInstitution (Instant Local Offset : Type) : Signature ⥤ Room.{0, 0, 0} :=
  SetSentences.institution (institution Instant Local Offset)

/-- Direct-image translation preserves and reflects satisfaction of a sentence family. -/
theorem setSatisfaction (f : S ⟶ T) (M : Model T Instant Local Offset)
    (Γ : Set (Sentence S Instant Local Offset)) :
    ((setInstitution Instant Local Offset).obj T).Sat (Discrete.mk M)
        ((corridor Instant Local Offset f).sen '' Γ) ↔
      ((setInstitution Instant Local Offset).obj S).Sat (Discrete.mk (M.reduct f)) Γ :=
  ((setInstitution Instant Local Offset).map f).sat (Discrete.mk M) Γ

end Silmaril.Logic.Datetime
