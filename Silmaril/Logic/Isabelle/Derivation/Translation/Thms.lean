module

public import Silmaril.Logic.Isabelle.Derivation.Translation.Defs

@[expose] public section

/-! # Lifting the Isabelle family. See `docs/projects/logic/derivation-translations.md`. -/

namespace Silmaril.Logic.Isabelle.Derivation

open CategoryTheory Institution Isabelle.Pure Consequence
open Institution.Metatheory (HolSig LogicalSystem)

universe u

/-- Agreement on global judgments promotes the comorphism to a logic comorphism. -/
def Presented.Hom.logicMap {A B : Presented.{u}} (f : Presented.Hom A B) :
    LogicalSystem.CoHom (logic.{u} A.axioms) (logic.{u} B.axioms) where
  Φ := f.sem.Φ
  ρ := f.sem.ρ
  map_derives S P φ d := by
    have h := map_judgments f.syn (.global S P) φ.val d
    erw [System.pullback, f.context_eq, f.formula_eq] at h
    exact h

variable {A B C : Axioms}

/-- With identity syntax, soundness supplies the full semantic component. -/
def Replacement.lift (r : Replacement A B) : Presented.mk.{u} A ⟶ Presented.mk.{u} B where
  syn := r.translation
  sem := ((included_iff_replacement.mpr ⟨r⟩).coHom.{u}).toInstCoHom
  context_eq S P := congrArg (Context.global S) (Set.image_id P).symm
  formula_eq _ _ := rfl

theorem Replacement.lift_comp (r : Replacement A B) (s : Replacement B C) :
    (r.comp s).lift.{u} = r.lift ≫ s.lift :=
  Presented.Hom.ext (r.translation_comp s) (deductiveFamily.map_comp
    (homOfLE (x := Deductive.mk A) (y := Deductive.mk B) (included_iff_replacement.mpr ⟨r⟩))
    (homOfLE (y := Deductive.mk C) (included_iff_replacement.mpr ⟨s⟩)))

theorem included_iff_compatible : Included A B ↔
    ∃ f : Presented.mk.{u} A ⟶ Presented.mk.{u} B, f.syn.ax = id ∧ f.syn.c = id :=
  ⟨fun h => (included_iff_replacement.mp h).elim (fun r => ⟨r.lift, rfl, rfl⟩),
   fun ⟨f, ha, hc⟩ => included_of_translation f.syn ha hc⟩

/-- Lift the whole family, simultaneously on proofs and concrete models. -/
def liftedFamily : Axioms ⥤ Presented.{u} where
  obj := Presented.mk
  map f := (Replacement.ofLE f.le).lift
  map_id A := Presented.Hom.ext (proofFamily.map_id A) (family.map_id A)
  map_comp f g := Presented.Hom.ext (proofFamily.map_comp f g) (family.map_comp f g)

theorem liftedFamily_obj_injective : Function.Injective liftedFamily.{u}.obj :=
  fun _ _ h => congrArg Presented.axioms h

theorem liftedFamily_faithful : liftedFamily.{u}.Faithful :=
  ⟨fun _ => Subsingleton.elim _ _⟩

theorem liftedFamily_proofs : liftedFamily.{u} ⋙ Presented.toProofs = proofFamily := rfl

theorem liftedFamily_institutions : liftedFamily.{u} ⋙ Presented.toInstitutions = family := rfl

theorem liftedFamily_logicMap (h : A ≤ B) :
    Presented.Hom.logicMap (liftedFamily.{u}.map (homOfLE h)) = inclusion h := rfl

end Silmaril.Logic.Isabelle.Derivation
