module

public import Silmaril.Machine.CalendarRecord.Defs
import Silmaril.Proofs.Machine.CalendarRecord.Consistency

@[expose] public section

namespace Silmaril.Machine.CalendarRecord

open CategoryTheory Silmaril.Logic.Institution Silmaril.Logic.Fragments

universe u

variable {p : Profile} {S T U : Signature p} {Label : Type u}

@[simp] theorem Model.reduct_id (M : Model S Label) : M.reduct (le_refl S) = M := rfl

theorem Model.reduct_comp (h : S ⊆ T) (k : T ⊆ U) (M : Model U Label) :
    M.reduct (h.trans k) = (M.reduct k).reduct h := rfl

theorem recordCorridor_id (S : Signature p) :
    recordCorridor Label (le_refl S) = 𝟙 (recordRoom S Label) := by
  apply Room.hom_ext
  · rfl
  · exact Functor.ext (fun _ => rfl)
      (fun _ _ _ => @Subsingleton.elim _ (Discrete.instSubsingletonDiscreteHom _ _) _ _)

theorem recordCorridor_comp (h : S ⊆ T) (k : T ⊆ U) :
    recordCorridor Label (h.trans k) = recordCorridor Label h ≫ recordCorridor Label k := by
  apply Room.hom_ext
  · rfl
  · exact Functor.ext (fun _ => rfl)
      (fun _ _ _ => @Subsingleton.elim _ (Discrete.instSubsingletonDiscreteHom _ _) _ _)

/-- Each inclusion keeps the profile and source fixed and restricts the available days. -/
def institution (p : Profile) (Label : Type u) : Signature p ⥤ Room.{u, u, u} :=
  conjunctionNegation.institution
    { obj := fun S => recordRoom S Label
      map := fun f => recordCorridor Label (leOfHom f)
      map_id := recordCorridor_id
      map_comp := fun f g => recordCorridor_comp (leOfHom f) (leOfHom g) }

theorem Sentence.holds_translate_iff (h : S ⊆ T) (M : Model T Label) (φ : Sentence S Label) :
    (φ.translate h).Holds M ↔ φ.Holds (M.reduct h) :=
  ((institution p Label).map (homOfLE h)).sat (Discrete.mk M) φ

/-- Explicit non-assignment excludes an assignment in the same source and day. -/
theorem Model.noAssignment_excludes (M : Model S Label) (source : Source) (day : S.Observation)
    (label : Label) (h : M.Holds ⟨⟨day, .noAssignment⟩, source⟩) :
    ¬ M.Holds ⟨⟨day, .assignment label⟩, source⟩ :=
  Proofs.noAssignment_excludes M source day label h

theorem Model.forgetSource_reduct (h : S ⊆ T) (M : Model T Label) (c : Claim S Label) :
    (M.reduct h).forgetSource c ↔ M.forgetSource (c.translate h) := Iff.rfl

/-- Source forgetting transports positive sentences. Each atom may use its own source witness. -/
theorem Model.forgetSource_positive (M : Model S Label) (φ : Positive (Atom S Label))
    (h : φ.eval M.Holds) : (φ.map Atom.toClaim).eval M.forgetSource :=
  (positive_satisfaction Atom.toClaim M.forgetSource φ).2
    (positive_preservation (fun a ha => ⟨a.source, ha⟩) φ h)

end Silmaril.Machine.CalendarRecord
