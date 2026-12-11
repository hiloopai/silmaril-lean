module

public import Silmaril.Logic.Isabelle.Logics.HOLCF.Models
public import Silmaril.Logic.Isabelle.Logics.HOLCF.Derivation
public import Silmaril.Logic.Isabelle.Logics.HOL.Thms
import Silmaril.Proofs.Logic.Isabelle.Logics.HOLCF.Sequents

@[expose] public section

/-! # Isomorphism on the HOL sequent fragment

Keep every unfolded model and only the image of the structural HOL
sequent translation. Outside this fragment use `fromNative`. -/

namespace Silmaril.Logic.Isabelle.Logics.HOLCF

open CategoryTheory Institution
open Institution.Metatheory (HolSig)

universe u
variable {S T : HolSig}

noncomputable abbrev Represented (S : HolSig) := Set.range (Isabelle.HOL.translate (S := S))

/-- HOLCF shares its sentence translation and inverse with Isabelle/HOL. -/
noncomputable abbrev sentenceEquiv (S : HolSig) : Metatheory.HOL.Seq S ≃ Represented S :=
  Logics.HOL.sentenceEquiv.{0} S

def fragmentRoom (S : HolSig) : Room.{0, u + 1, u + 1} where
  Sen := Represented S
  Mod := ((rooms.{u} axioms).obj S).Mod
  Sat M p := ((rooms axioms).obj S).Sat M p.val

def fragmentCorridor (f : S ⟶ T) : fragmentRoom.{u} S ⟶ fragmentRoom T where
  sen := (Logics.HOL.corridor.{u} f).sen
  mod := ((rooms axioms).map f).mod
  sat M p := ((rooms axioms).map f).sat M p.val

abbrev fragment : CoIns.{0, 0, 0, u + 1, u + 1} where
  Sign := HolSig
  I := {
    obj := fragmentRoom
    map := fragmentCorridor
    map_id S :=
      let h := congrArg Corridor.mod ((rooms.{u} axioms).map_id S)
      Room.hom_ext rfl h
    map_comp f g :=
      let h := congrArg Corridor.mod ((rooms.{u} axioms).map_comp f g)
      Room.hom_ext rfl h }

def embedFragment : fragment.{u} ⟶ inst.{u} :=
  ⟨𝟭 _, { app := fun _ => ⟨Subtype.val, 𝟭 _, fun _ _ => Iff.rfl⟩
          naturality := fun _ _ _ => Room.hom_ext rfl rfl }⟩

/-- Curry the hypotheses and forget the prescribed Boolean judgment. -/
noncomputable def toFragment (S : HolSig) : nativeRoom.{u} S ⟶ fragmentRoom S where
  sen := sentenceEquiv S
  mod := modelProjection S
  sat := (corridor S).sat

/-- Invert the sequent encoding and expand the native model. -/
noncomputable def ofFragment (S : HolSig) : fragmentRoom.{u} S ⟶ nativeRoom S where
  sen := (sentenceEquiv S).symm
  mod := Discrete.functor expand
  sat M p := by
    obtain ⟨s, rfl⟩ := (sentenceEquiv S).surjective p
    rw [Equiv.symm_apply_apply]
    exact ((corridor S).sat (expand M.as) s).symm

noncomputable def roomIso (S : HolSig) : nativeRoom.{u} S ≅ fragmentRoom S where
  hom := toFragment S
  inv := ofFragment S
  hom_inv_id := Room.hom_ext (funext (sentenceEquiv S).left_inv)
    (CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ =>
      Subsingleton.elim (h := Discrete.instSubsingletonDiscreteHom _ _) _ _)
  inv_hom_id := Room.hom_ext (funext (sentenceEquiv S).right_inv)
    (CategoryTheory.Functor.ext (modelEquiv S).right_inv fun _ _ _ =>
      InducedCategory.hom_ext (Subsingleton.elim (h := Discrete.instSubsingletonDiscreteHom _ _) _ _))

noncomputable def roomsIso : native.{u}.I ≅ fragment.{u}.I :=
  NatIso.ofComponents roomIso fun _ => Room.hom_ext rfl
    (CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ =>
      Subsingleton.elim (h := Discrete.instSubsingletonDiscreteHom _ _) _ _)

/-- Isomorphism of institutions with comorphisms, relative to the represented syntax. -/
noncomputable def fragmentIso : native.{u} ≅ fragment.{u} where
  hom := ⟨𝟭 HolSig, roomsIso.hom⟩
  inv := ⟨𝟭 HolSig, roomsIso.inv⟩
  hom_inv_id := Inst.CoHom.ext rfl roomsIso.hom_inv_id
  inv_hom_id := Inst.CoHom.ext rfl roomsIso.inv_hom_id

theorem factorization : fragmentIso.{u}.hom ≫ embedFragment = fromNative :=
  Inst.CoHom.ext rfl (NatTrans.ext (funext fun _ => Room.hom_ext rfl rfl))

/-- Keep the HOL sequent syntax and require the domain interpretation. -/
def restrictNative : Logics.HOL.native.{u} ⟶ native.{u} where
  Φ := 𝟭 HolSig
  ρ := {
    app _ := { sen := id, mod := Discrete.functor fun M => Discrete.mk M.val,
               sat := fun _ _ => Iff.rfl }
    naturality _ _ _ := Room.hom_ext rfl (CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ =>
      Subsingleton.elim (h := Discrete.instSubsingletonDiscreteHom _ _) _ _) }

/-- Extending HOL by the instance and translating sequents commute. -/
theorem native_square :
    Logics.HOL.fromNative.{u} ≫ fromNativeHOL = restrictNative ≫ fromNative :=
  Inst.CoHom.ext rfl (NatTrans.ext (funext fun _ => Room.hom_ext rfl
    (CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ =>
      Subsingleton.elim (h := Discrete.instSubsingletonDiscreteHom _ _) _ _)))

/-- A bare Pure parameter cannot be in the image of a HOL sequent. -/
theorem fromNative_not_isIso : ¬ IsIso (show native.{u} ⟶ inst.{u} from fromNative) :=
  Proofs.fromNative_not_isIso

end Silmaril.Logic.Isabelle.Logics.HOLCF
