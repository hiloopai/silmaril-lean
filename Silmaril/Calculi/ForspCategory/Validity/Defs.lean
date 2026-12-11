module

public import Silmaril.Calculi.ForspCategory.Institution.Thms

/-! # Quotienting programs by the equations valid in every Forsp model -/

@[expose] public section
namespace Silmaril.Calculi.ForspCategory

open CategoryTheory

variable {A B : Signature}

def Valid (φ : Sentence A) : Prop := ∀ M : Model A, M.Sat φ

theorem valid_iff_full (φ : Sentence A) : Valid φ ↔ ∀ M : Model A, M.full.Sat φ :=
  ⟨fun h M => h M.full, fun h M => M.of_full φ (h M)⟩

theorem Valid.translate (σ : A ⟶ B) {φ : Sentence A} (h : Valid φ) : Valid (translate σ φ) :=
  fun M => (Model.satisfaction σ M φ).mpr (h (M.reduct σ))

theorem valid_eq_iff (f g : A.Code) :
    Valid (.eq f g) ↔ ∀ M : Model A, M.meaning f = M.meaning g := by
  simp only [valid_iff_full, Model.full_eq_iff]

theorem Valid.eq_seq {a a' b b' : A.Code} (ha : Valid (.eq a a')) (hb : Valid (.eq b b')) :
    Valid (.eq (a.seq b) (a'.seq b')) := by
  rw [valid_eq_iff] at ha hb ⊢
  intro M
  rw [M.meaning_seq, M.meaning_seq, ha M, hb M]

theorem Valid.le_seq {a a' b b' : A.Code} (ha : Valid (.le a a')) (hb : Valid (.le b b')) :
    Valid (.le (a.seq b) (a'.seq b')) :=
  fun M => M.of_full _ (M.full_le_seq (ha M.full) (hb M.full))

/-- Unlike equality for just one calling convention, validity is a congruence. -/
def validRel (A : Signature) : HomRel A.programs :=
  fun _ _ f g => Valid (.eq f g : Sentence A)

instance (A : Signature) : Congruence (validRel A) where
  equivalence :=
    { refl := fun _ _ => rfl
      symm := fun h M => (h M).symm
      trans := fun h k M => (h M).trans (k M) }
  comp_left _ _ _ h := Valid.eq_seq (fun _ => rfl) h
  comp_right _ h := Valid.eq_seq h (fun _ => rfl)

abbrev ValidPrograms (A : Signature) := CategoryTheory.Quotient (validRel A)

def projectValid (A : Signature) : A.programs ⥤ ValidPrograms A :=
  CategoryTheory.Quotient.functor (validRel A)

/-- Each interpretation descends to the same category of programs. -/
def Model.validSemantics (M : Model A) : ValidPrograms A ⥤ RelCat :=
  CategoryTheory.Quotient.lift _ M.functor (fun _ _ f g h => (M.full_eq_iff_map f g).mp (h M.full))

/-- Public alphabet changes descend to the quotient by satisfaction invariance. -/
def renameValid (σ : A ⟶ B) : ValidPrograms A ⥤ ValidPrograms B :=
  CategoryTheory.Quotient.lift _ (renamingFunctor σ ⋙ projectValid B)
    (fun _ _ _ _ h => CategoryTheory.Quotient.sound _ (Valid.translate σ h))

end Silmaril.Calculi.ForspCategory
