module

public import Silmaril.Logic.HOLLight.TypeDefinition.Thms
public import Silmaril.Logic.Isabelle.Logics.HOLCF.Defs
public import Silmaril.Logic.Isabelle.Logics.HOLCF.Expansion
import Silmaril.Proofs.Logic.Isabelle.Logics.HOLCF.Domain
import Silmaril.Proofs.Logic.Isabelle.Logics.HOLCF.Models

@[expose] public section

/-! # Representation and institution comparison for Isabelle/HOLCF -/

namespace Silmaril.Logic.Isabelle.Logics.HOLCF

open OmegaCompletePartialOrder CategoryTheory Institution HOLLight
open Institution.Metatheory (HolSig)

universe u

variable {I D C : Type u} {S : HolSig}

theorem ascending_iff [Preorder D] (Y : ℕ → D) : Ascending Y ↔ Monotone Y :=
  Proofs.ascending_iff Y

section Functions

variable {A B : Type*} [OmegaCompletePartialOrder A] [OmegaCompletePartialOrder B]

theorem cont_iff (f : A → B) : Cont f ↔ ωScottContinuous f := Proofs.cont_iff f

/-- The cpodef subset and the native continuous maps have the same functions
and order, also between different, possibly unpointed cpos. -/
def cfunIso : CFun A B ≃o (A →𝒄 B) where
  toFun f := ContinuousHom.ofFun f.val ((cont_iff _).mp f.property)
  invFun g := ⟨g, (cont_iff _).mpr g.ωScottContinuous⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

end Functions

/-- The class and definition laws characterize the native representation exactly. -/
theorem representation_iff (R : Operations I D C) :
    (∀ l, R.law l) ↔ Nonempty (Representation R) :=
  ⟨Proofs.of_laws, fun ⟨r⟩ => Proofs.laws r⟩

theorem rule_of_laws (R : Operations I D C) (h : ∀ l, R.law l) (k : Rule) : R.rule k :=
  ((representation_iff R).mp h).elim fun r => Proofs.rules r k

section TypeDefinition

open HOLLight.TypeDefinition
variable {A : Carrier.{u}} {R : Operations I A C} (r : Representation R)

include r in
/-- A constant function witnesses the inhabited subset required by cpodef. -/
theorem Representation.inhabited : ∃ f, Carrier.Truth (R.cont f) :=
  letI := r.cpo
  ⟨fun _ => R.bottom, (r.cont _).mpr ωScottContinuous.const⟩

/-- Compare the represented type directly with the existing HOL predicate carrier. -/
def Representation.typedefEquiv : C ≃ PredicateCarrier (A := Carrier.arr A A) R.cont r.inhabited where
  toFun F := ⟨R.rep F, (representation_iff R).mpr ⟨r⟩ .repCont F⟩
  invFun f := R.abs f.val
  left_inv := (representation_iff R).mpr ⟨r⟩ .absRep
  right_inv f := Subtype.ext ((representation_iff R).mpr ⟨r⟩ .repAbs f.val f.property)

theorem Representation.typedef_rep (F : C) :
    HOLLight.TypeDefinition.rep (r.typedefEquiv F) = R.rep F := rfl

theorem Representation.typedef_abs (f : A → A) (hf : Carrier.Truth (R.cont f)) :
    r.typedefEquiv (R.abs f) = HOLLight.TypeDefinition.abs (A := Carrier.arr A A) R.cont r.inhabited f :=
  Subtype.ext (((representation_iff R).mpr ⟨r⟩ .repAbs f hf).trans
    ((rep_abs_iff (A := Carrier.arr A A) r.inhabited f).mpr hf).symm)

end TypeDefinition

theorem standard_rep [OmegaCompletePartialOrder D] [OrderBot D] :
    Nonempty (Representation (standard D)) := Proofs.standard_rep

/-- A closed, monomorphic quotation agrees with its predicate on the chosen model. -/
theorem valid_closed {P : HOLLight.Model.{u} signature.sig → Prop}
    (q : HOL.Shallow.Quote signature [] (fun M _ _ _ _ => P M))
    (M : HOLLight.Model.{u} signature.sig) : Pure.Valid (Isabelle.HOL.expand M) q.sentence ↔ P M :=
  Proofs.valid_closed q M

theorem law_valid (M : HOLLight.Model.{u} signature.sig) (l : Law) :
    Pure.Valid (Isabelle.HOL.expand M) l.sentence ↔ (read M).law l := Proofs.law_valid M l

theorem rule_valid (M : HOLLight.Model.{u} signature.sig) (r : Rule) :
    Pure.Valid (Isabelle.HOL.expand M) r.sentence ↔ (read M).rule r := Proofs.rule_valid M r

theorem definitions_iff (M : Pure.Model.{u} S) :
    Discrete.mk M ∈ (Pure.room S).modelsOf (definitions.obj S) ↔
      M.judge = Carrier.Truth ∧ Interprets M.object := Proofs.definitions_iff M

/-- Every unfolded model carries a native interpretation of the declared instance.
Conversely that interpretation and Boolean truth suffice at every signature. -/
theorem models_iff (M : Pure.Model.{u} S) :
    Discrete.mk M ∈ (Pure.room S).modelsOf (axioms.obj S) ↔
      M.judge = Carrier.Truth ∧ Interprets M.object := Proofs.models_iff M

theorem closure_eq : AxiomFamily.semanticClosure Pure.inst.{u} definitions =
    AxiomFamily.semanticClosure Pure.inst.{u} axioms :=
  (AxiomFamily.semanticClosure_eq_iff Pure.inst.{u} _ _).mpr fun _ =>
    Set.ext fun M => (definitions_iff M.as).trans (models_iff M.as).symm

/-- Adding the derived rules is an isomorphism of unfolded institutions. -/
theorem rules_isIso : IsIso (family.{u}.map (homOfLE definitions_le)) :=
  AxiomFamily.isIso_comorphism Pure.inst.{u} definitions_le closure_eq

/-- No instance laws are imposed without the complete declaration block. -/
theorem axioms_eq_of_missing (h : ¬ signature ≤ S) : axioms.obj S = HOL.Native.theory.obj S := by
  refine Set.Subset.antisymm ?_ (nativeHOL_le S)
  rintro _ ((hp | ⟨k, _⟩) | ⟨k, _⟩)
  exacts [hp, (h k).elim, (h k).elim]

/-- Any pointed ω-cpo realizes the signature, also in arbitrary further extensions. -/
theorem domainModel_interprets (D : Type u) [OmegaCompletePartialOrder D] [OrderBot D] :
    Interprets (domainModel D) := fun _ => standard_rep (D := D)

noncomputable def domainInterpretation (D : Type u) [OmegaCompletePartialOrder D] [OrderBot D]
    (h : signature ≤ S) : NativeModel.{u} S :=
  ⟨Metatheory.HOL.Model.expand h (domainModel D), fun _ => by
    rw [Metatheory.HOL.Model.reduct_expand]
    exact domainModel_interprets D le_rfl⟩

/-- Standard judgment expansion of an independently interpreted HOL model. -/
def expand (M : NativeModel.{u} S) : ((rooms.{u} axioms).obj S).Mod :=
  AxiomFamily.model Pure.inst.{u} axioms S (Discrete.mk (Isabelle.HOL.expand M.val))
    ((models_iff _).mpr ⟨rfl, M.property⟩)

theorem interpreted (M : ((rooms.{u} axioms).obj S).Mod) :
    M.obj.as.judge = Carrier.Truth ∧ Interprets M.obj.as.object :=
  (models_iff M.obj.as).mp (AxiomFamily.models_axioms Pure.inst.{u} S M)

def project (M : ((rooms.{u} axioms).obj S).Mod) : NativeModel.{u} S :=
  ⟨M.obj.as.object, (interpreted M).2⟩

/-- Inverse on model objects, including unused HOL symbols. -/
def modelEquiv (S : HolSig) : NativeModel.{u} S ≃ ((rooms.{u} axioms).obj S).Mod where
  toFun := expand
  invFun := project
  left_inv _ := rfl
  right_inv M := by
    have hj := (interpreted M).1
    rcases M with ⟨⟨m, j⟩, h⟩
    cases hj; rfl

def modelProjection (S : HolSig) :
    ((rooms.{u} axioms).obj S).Mod ⥤ (nativeRoom.{u} S).Mod where
  obj M := Discrete.mk (project M)
  map f := eqToHom (congrArg Discrete.mk (Subtype.ext (congrArg Pure.Model.object
    (Discrete.eq_of_hom ((AxiomFamily.forget Pure.inst.{u} S axioms).map f)))))

noncomputable def corridor (S : HolSig) : nativeRoom.{u} S ⟶ (rooms.{u} axioms).obj S where
  sen := HOL.translate
  mod := modelProjection S
  sat M s := HOL.translate_valid M.obj.as (interpreted M).1 s

/-- A natural, satisfaction-preserving translation of native HOL sequents. -/
noncomputable def fromNative : Inst.CoHom native.{u} inst.{u} where
  Φ := 𝟭 HolSig
  ρ := {
    app := corridor
    naturality _ _ _ := Room.hom_ext rfl (CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ =>
      Subsingleton.elim (h := Discrete.instSubsingletonDiscreteHom _ _) _ _) }

theorem modelExpansive (S : HolSig) : Corridor.ModelExpansive (corridor.{u} S) :=
  fun M => ⟨expand M.as, rfl⟩

/-- Semantic consequence in either direction, for arbitrary sets of HOL sequents. -/
theorem entails_iff (Γ : Set (Metatheory.HOL.Seq S)) (s : Metatheory.HOL.Seq S) :
    (nativeRoom.{u} S).Entails Γ s ↔
      ((rooms.{u} axioms).obj S).Entails (HOL.translate '' Γ) (HOL.translate s) :=
  (corridor S).entails_map_iff (modelExpansive S) Γ s

/-- A derivation in the existing HOL Light kernel gives semantic consequence
also under the domain interpretation. -/
theorem derivable_sound {Γ : Set (Metatheory.HOL.Seq S)} {s : Metatheory.HOL.Seq S}
    (d : Metatheory.HOL.Derivable S Γ s) :
    ((rooms.{u} axioms).obj S).Entails (HOL.translate '' Γ) (HOL.translate s) :=
  AxiomFamily.entails_mono Pure.inst.{u} S hol_le (HOL.derivable_sound d)

end Silmaril.Logic.Isabelle.Logics.HOLCF
