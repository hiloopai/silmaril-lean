module

public import Silmaril.SSA.FreydInstitution.Dispatch

/-! # Validity, change of effect representation and consequence -/

@[expose] public section
namespace Silmaril.SSA.FreydInstitution

open CategoryTheory Opposite _root_.SSA CalculusInstitution Silmaril.Logic.Institution

variable {S : Sig}

/-- All small indexed Elgot Freyd backgrounds, including the syntactic model. -/
abbrev small := family (id : World.{0,0,0} → _)

theorem direct_valid_iff (e : Equation directQ S) :
    (∀ M, (small.directInst.I.obj S).Sat M ⟨e⟩) ↔ e.lhs = e.rhs := by
  obtain ⟨a, rfl⟩ := direct_onto e
  exact (Freyd.iter_valid_iff a).trans (@Quotient.eq _ (Eqv.setoid S _ _) a.lhs a.rhs).symm

theorem label_valid_iff (e : Equation labelQ S) :
    (∀ M, (small.labelInst.I.obj S).Sat M ⟨e⟩) ↔ e.lhs = e.rhs := by
  obtain ⟨a, rfl⟩ := label_onto e
  exact (Freyd.lab_valid_iff a).trans (@Quotient.eq _ (LEqv.setoid S _ _ _) a.lhs a.rhs).symm

theorem encoded_valid_iff (e : Equation encoded S) :
    (∀ M, (small.encodedInst.I.obj S).Sat M ⟨e⟩) ↔ e.lhs = e.rhs :=
  direct_valid_iff (forget e)

theorem encoded_linked_iff (p : Sentence encoded S) :
    (∀ M, ((small.sem encodedSem).room S).Sat M p) ↔
      (encodedAction.inline p).lhs = (encodedAction.inline p).rhs :=
  (forall_congr' (small.encoded_inline S p)).trans (encoded_valid_iff _)

universe w v u i
variable {H : Type i} {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
  {K : H → IndexedElgotFreyd.{w} V} {I J : Freyd.Model K S}

theorem direct_iso (g : Freyd.ModelIso I J) (e : Equation directQ S) :
    ((isos K).directInst.I.obj S).Sat J ⟨e⟩ ↔ ((isos K).directInst.I.obj S).Sat I ⟨e⟩ := by
  obtain ⟨a, rfl⟩ := direct_onto e
  exact g.direct_iff a.lhs a.rhs

theorem label_iso (g : Freyd.ModelIso I J) (e : Equation labelQ S) :
    ((isos K).labelInst.I.obj S).Sat J ⟨e⟩ ↔ ((isos K).labelInst.I.obj S).Sat I ⟨e⟩ := by
  obtain ⟨a, rfl⟩ := label_onto e
  exact g.label_iff a.lhs a.rhs

theorem encoded_iso (g : Freyd.ModelIso I J) (e : Equation encoded S) :
    ((isos K).encodedInst.I.obj S).Sat J ⟨e⟩ ↔ ((isos K).encodedInst.I.obj S).Sat I ⟨e⟩ :=
  direct_iso g (forget e)

namespace Models

variable {b : H → World.{w,v,u}} (B : Models b)

theorem entails_encode (Δ : Set (B.labelInst.I.obj S).Sen) (p : (B.labelInst.I.obj S).Sen) :
    (B.labelInst.I.obj S).Entails Δ p ↔ (B.encodedInst.I.obj S).Entails
      ((B.encode.ρ.app S).sen '' Δ) ((B.encode.ρ.app S).sen p) :=
  Corridor.entails_map_iff (B.encode.ρ.app S) (fun M => ⟨M, rfl⟩) Δ p

theorem entails_C (Δ : Set (B.directInst.I.obj S).Sen) (p : (B.directInst.I.obj S).Sen) :
    (B.directInst.I.obj S).Entails Δ p ↔ (B.labelInst.I.obj S).Entails
      ((B.nativeC.ρ.app S).sen '' Δ) ((B.nativeC.ρ.app S).sen p) :=
  Corridor.entails_map_iff (B.nativeC.ρ.app S) (fun M => ⟨M, rfl⟩) Δ p

/-- Even though D can identify judgments, it preserves and reflects
consequence with arbitrary premises. -/
theorem entails_D (Δ : Set (B.labelInst.I.obj S).Sen) (p : (B.labelInst.I.obj S).Sen) :
    (B.labelInst.I.obj S).Entails Δ p ↔ (B.directInst.I.obj S).Entails
      ((B.nativeD.ρ.app S).sen '' Δ) ((B.nativeD.ρ.app S).sen p) :=
  Corridor.entails_map_iff (B.nativeD.ρ.app S) (fun M => ⟨M, rfl⟩) Δ p

end Models
end Silmaril.SSA.FreydInstitution
