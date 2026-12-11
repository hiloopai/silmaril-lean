module

public import Silmaril.Logic.Isabelle.Dialect.Native
public import Silmaril.Logic.Institution.AxiomFamily.Labelled.Fibre

@[expose] public section

/-! # Standard HOL sequents in the two Isabelle/X institutions -/

namespace Silmaril.Logic.Isabelle.Dialect.HOL

open CategoryTheory Institution Institution.AxiomFamily
open Institution.Metatheory (HolSig)
open Logics.HOL (axioms fragment native fragmentIso)

universe u

/-- Compare native HOL with the total institution at the enlarged HOL dialect. -/
noncomputable def fromNative : Inst.CoHom native.{u} Dialect.inst.{u} :=
  Inst.CoHom.comp Logics.HOL.fromNative (fixed axioms).toInstCoHom

/-- Factor the whole comorphism through the represented sequents. -/
theorem fromNative_eq :
    fromNative.{u} = Inst.CoHom.comp (fragmentIso.hom ≫ Logics.HOL.inclusion)
      (fixed axioms).toInstCoHom :=
  congrArg (fun f => Inst.CoHom.comp f (fixed axioms).toInstCoHom) Logics.HOL.fromNative_eq

/-- The represented fragment uses the full fixed-dialect model reduct. -/
theorem fixed_reduct {S T : HolSig} (f : S ⟶ T) :
    (Dialect.inst.{u}.I.map ((fixed.{u} axioms).Φ.map f)).mod =
      (Logics.HOL.sequentRooms.{u}.map f).mod :=
  congrArg Corridor.mod ((fixed.{u} axioms).ρ.naturality f).symm

theorem fixed_sentence {S T : HolSig} (f : S ⟶ T) (p : (Logics.HOL.room.{u} S).Sen) :
    (Dialect.inst.{u}.I.map ((fixed.{u} axioms).Φ.map f)).sen p.val =
      ((Logics.HOL.sequentRooms.{u}.map f).sen p).val := rfl

theorem fromNative_modelExpansive : fromNative.{u}.ModelExpansive :=
  Logics.HOL.modelExpansive.comp (IndexedCoInst.ι_modelExpansive family axioms)

theorem viaDialect_eq :
    viaDialect Logics.HOL.fromNative.{u} = Inst.CoHom.comp fragmentIso.hom
      (viaDialect Logics.HOL.inclusion) :=
  congrArg viaDialect Logics.HOL.fromNative_eq

/-- Restrict to ordinary sequent translations and models labelled exactly HOL. -/
def labelledRoom (S : HolSig) : Room.{0, u + 1, u + 1} where
  Sen := (Logics.HOL.room.{u} S).Sen
  Mod := Cat.of (Labelled.hasLabel Pure.inst.{u} S axioms).FullSubcategory
  Sat M p := (modelInst.{u}.I.obj S).Sat M.obj (.inl p.val)

/-- Reuse the image syntax. The two model maps forget and restore the label. -/
def tagIso (S : HolSig) : Logics.HOL.room.{u} S ≅ labelledRoom.{u} S where
  hom := ⟨id, Labelled.ofFibre Pure.inst.{u} S axioms, fun _ _ => Iff.rfl⟩
  inv := ⟨id, Labelled.toFibre Pure.inst.{u} S axioms, fun _ _ => Iff.rfl⟩
  hom_inv_id := Room.hom_ext rfl (Labelled.toFibre_ofFibre Pure.inst.{u} S axioms)
  inv_hom_id := Room.hom_ext rfl (Labelled.ofFibre_toFibre Pure.inst.{u} S axioms)

def labelledRooms : HolSig ⥤ Room.{0, u + 1, u + 1} :=
  Logics.HOL.sequentRooms.copyObj labelledRoom tagIso

abbrev labelledFragment : CoIns.{0, 0, 0, u + 1, u + 1} :=
  { Sign := HolSig, I := labelledRooms }

/-- Vocabulary extensions act by restriction of the actual labelled corridor. -/
theorem map_sentence {S T : HolSig} (f : S ⟶ T) (p : (labelledRoom.{u} S).Sen) :
    (modelInst.{u}.I.map f).sen (.inl p.val) = .inl ((labelledRooms.{u}.map f).sen p).val := rfl

theorem map_reduct {S T : HolSig} (f : S ⟶ T) :
    (labelledRooms.{u}.map f).mod ⋙ (Labelled.hasLabel Pure.inst.{u} S axioms).ι =
      (Labelled.hasLabel Pure.inst.{u} T axioms).ι ⋙ (modelInst.{u}.I.map f).mod :=
  congrArg (fun F => F ⋙ (Labelled.hasLabel Pure.inst.{u} T axioms).ι ⋙ (modelInst.{u}.I.map f).mod)
    (Labelled.ofFibre_toFibre Pure.inst.{u} T axioms)

def fibreIso : fragment.{u} ≅ labelledFragment.{u} :=
  let e := Logics.HOL.sequentRooms.isoCopyObj labelledRoom tagIso
  { hom := ⟨𝟭 HolSig, e.hom⟩
    inv := ⟨𝟭 HolSig, e.inv⟩
    hom_inv_id := Inst.CoHom.ext rfl e.hom_inv_id
    inv_hom_id := Inst.CoHom.ext rfl e.inv_hom_id }

/-- A two-sided isomorphism over all HOL signatures, with all arrows of the exact fibre. -/
noncomputable def labelledIso : native.{u} ≅ labelledFragment.{u} :=
  fragmentIso ≪≫ fibreIso

/-- An exact label in particular satisfies the lower bound used by `encode`. -/
def toRequired (S : HolSig) :
    (labelledRoom.{u} S).Mod ⥤ (Labelled.requirement Pure.inst.{u} S axioms).Models :=
  ObjectProperty.lift _ (Labelled.hasLabel Pure.inst.{u} S axioms).ι
    (fun M => (Labelled.requirement_iff Pure.inst.{u} S axioms _).mpr M.property.ge)

theorem labelledIso_sen {S : HolSig} (s : Metatheory.HOL.Seq S) :
    ((labelledIso.{u}.hom.ρ.app S).sen s).val = Isabelle.HOL.translate s := rfl

/-- Restricting the requirement comparison gives the isomorphism's entire model functor. -/
theorem labelledIso_mod (S : HolSig) :
    (labelledIso.{u}.hom.ρ.app S).mod =
      toRequired S ⋙ ((viaDialect Logics.HOL.fromNative.{u}).ρ.app S).mod := rfl

theorem labelledIso_expand {S : HolSig} (M : HOLLight.Model.{u} S.sig) :
    ((labelledIso.{u}.inv.ρ.app S).mod.obj (Discrete.mk M)).obj =
      (Labelled.tag Pure.inst.{u} S axioms).obj (Logics.HOL.expand M) := rfl

/-- A Pure tautology need not be one of the declared HOL rule instances. -/
private def tautology (S : HolSig) : Pure.Sentence S :=
  ⟨.imp (.param 0) (.param 0), trivial, trivial⟩

private theorem distinct_labels (S : HolSig) : axioms ≠ Derivation.closure axioms := by
  have hp := (Derivation.mem_closure axioms S (tautology S)).mpr (.impI trivial (.hyp trivial (.head _)))
  intro e
  rcases e.ge S hp with h | h <;> cases h

/-- Every HOL model also admits the deductively closed label by soundness. -/
private def closedLabel {S : HolSig} (M : HOLLight.Model.{u} S.sig) :
    (Labelled.requirement Pure.inst.{u} S axioms).Models :=
  let N : Labelled.Model Pure.inst.{u} S :=
    ⟨(Discrete.mk (Derivation.closure axioms), (Logics.HOL.expand M).obj),
     fun _ h => deductiveClosure_le_semanticClosure.{u} axioms S h _ (Isabelle.HOL.Native.expand_models M)⟩
  ⟨N, (Labelled.requirement_iff _ _ _ _).mpr (Derivation.closure.le_closure _)⟩

/-- Under a lower bound, two different labels can reduce to the same native model. -/
theorem required_reduct_not_injective {S : HolSig} (M : HOLLight.Model.{u} S.sig) :
    ¬ Function.Injective ((viaDialect Logics.HOL.fromNative.{u}).ρ.app S).mod.obj :=
  fun h => distinct_labels S (congrArg (fun N : (Labelled.requirement Pure.inst.{u} S axioms).Models =>
    Labelled.label Pure.inst.{u} N.obj)
    (h (a₁ := (Labelled.retag Pure.inst.{u} S axioms).obj (Logics.HOL.expand M))
      (a₂ := closedLabel M) rfl))

end Silmaril.Logic.Isabelle.Dialect.HOL
