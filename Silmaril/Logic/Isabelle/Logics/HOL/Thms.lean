module

public import Silmaril.Logic.Isabelle.Logics.HOL.Defs
import Silmaril.Proofs.Logic.Isabelle.Logics.HOL.Translation

@[expose] public section

namespace Silmaril.Logic.Isabelle.Logics.HOL

open CategoryTheory Institution
open Institution.Metatheory (HolSig)
open Isabelle.HOL (translate)

universe u

variable {S : HolSig}

theorem translate_injective : Function.Injective (@translate S) :=
  Proofs.Logic.Isabelle.Logics.HOL.translate_injective

/-- Pure proposition parameters are outside the sequent image. -/
theorem param_not_mem (n : ℕ) :
    (⟨.param n, trivial⟩ : Pure.Sentence S) ∉ Set.range (@translate S) :=
  Proofs.Logic.Isabelle.Logics.HOL.param_not_mem n

noncomputable def sentenceEquiv (S : HolSig) : Metatheory.HOL.Seq S ≃ (room.{u} S).Sen :=
  Equiv.ofInjective translate translate_injective

theorem judge_eq (M : (room.{u} S).Mod) : M.obj.as.judge = HOLLight.Carrier.Truth :=
  (Isabelle.HOL.Native.models_iff _).mp (AxiomFamily.models_axioms Pure.inst.{u} S M)

theorem expand_reduct (M : (room.{u} S).Mod) : expand M.obj.as.object = M :=
  ObjectProperty.FullSubcategory.ext (congrArg Discrete.mk
    (congrArg (Pure.Model.mk M.obj.as.object) (judge_eq M).symm))

/-- At each signature the two directions are currying and decoding, with
forgetful reduction and canonical expansion of standard models. -/
noncomputable def roomIso (S : HolSig) : Metatheory.HOL.room.{u} S ≅ room.{u} S :=
  let e := sentenceEquiv.{u} S
  { hom :=
      { sen := e
        mod := (fromNative.{u}.ρ.app S).mod
        sat M s := Isabelle.HOL.translate_valid M.obj.as (judge_eq M) s }
    inv :=
      { sen := e.symm
        mod := Discrete.functor expand
        sat M p := (Isabelle.HOL.translate_valid (Isabelle.HOL.expand M.as) rfl (e.symm p)).symm.trans
          (iff_of_eq (congrArg (fun q => (room S).Sat (expand M.as) q) (e.apply_symm_apply p))) }
    hom_inv_id := Room.hom_ext (funext e.symm_apply_apply)
      (CategoryTheory.Functor.ext (fun _ => rfl)
        (fun _ _ _ => Subsingleton.elim (h := Discrete.instSubsingletonDiscreteHom _ _) _ _))
    inv_hom_id := Room.hom_ext (funext e.apply_symm_apply)
      (CategoryTheory.Functor.ext (fun M => expand_reduct M)
        (fun _ _ _ => InducedCategory.hom_ext (Subsingleton.elim
          (h := Discrete.instSubsingletonDiscreteHom _ _) _ _))) }

noncomputable def roomsIso : Metatheory.HOL.inst.{u} ≅ sequentRooms.{u} :=
  NatIso.ofComponents roomIso fun _ => Room.hom_ext rfl
    (CategoryTheory.Functor.ext (fun _ => rfl)
      (fun _ _ _ => Subsingleton.elim (h := Discrete.instSubsingletonDiscreteHom _ _) _ _))

/-- The isomorphism is natural over the entire category of HOL signatures. -/
noncomputable def fragmentIso : native.{u} ≅ fragment.{u} where
  hom := ⟨𝟭 HolSig, roomsIso.hom⟩
  inv := ⟨𝟭 HolSig, roomsIso.inv⟩
  hom_inv_id := Inst.CoHom.ext rfl roomsIso.hom_inv_id
  inv_hom_id := Inst.CoHom.ext rfl roomsIso.inv_hom_id

theorem fromNative_eq : fromNative.{u} = fragmentIso.hom ≫ inclusion :=
  Inst.CoHom.ext rfl (NatTrans.ext (funext fun _ => Room.hom_ext rfl rfl))

theorem modelExpansive : Inst.CoHom.ModelExpansive fromNative.{u} :=
  fun _ M => ⟨expand M.as, rfl⟩

theorem entails_iff (Γ : Set (Metatheory.HOL.Seq S)) (p : Metatheory.HOL.Seq S) :
    (Metatheory.HOL.room.{u} S).Entails Γ p ↔
      ((rooms.{u} axioms).obj S).Entails (translate '' Γ) (translate p) :=
  Inst.CoHom.entails_iff fromNative modelExpansive S Γ p

/-- The particular comorphism to the full Pure language cannot be an isomorphism. -/
theorem fromNative_not_isIso : ¬ IsIso fromNative.{u} :=
  Proofs.Logic.Isabelle.Logics.HOL.fromNative_not_isIso

end Silmaril.Logic.Isabelle.Logics.HOL
