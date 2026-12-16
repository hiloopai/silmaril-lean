module

public import Silmaril.SSA.FreydInstitution.Institutions

/-! # The exact image of Freyd.C -/

@[expose] public section
namespace Silmaril.SSA.FreydInstitution.Models

open CategoryTheory Opposite _root_.SSA CalculusInstitution Silmaril.Logic.Institution

universe w v u i
variable {H : Type i} {b : H → World.{w,v,u}} (B : Models b) {S : Sig}

def nativeC : B.directInst.CoHom B.labelInst where
  Φ := 𝟭 Sig
  ρ :=
    { app := fun _ => ⟨fun e => ⟨C e.down⟩, 𝟭 _, fun M e => B.holds_restore M (single e.down)⟩
      naturality := fun _ _ f =>
        Room.hom_ext (funext fun e => congrArg ULift.up (C_natural f e.down).symm) rfl }

def nativeD : B.labelInst.CoHom B.directInst where
  Φ := 𝟭 Sig
  ρ :=
    { app := fun _ => ⟨fun e => ⟨D e.down⟩, 𝟭 _, fun M e => B.holds_equations M e.down⟩
      naturality := fun _ _ f =>
        Room.hom_ext (funext fun e => congrArg ULift.up (D_map f e.down)) rfl }

theorem retract : B.nativeC.comp B.nativeD = .id B.directInst :=
  Inst.CoHom.ext rfl (NatTrans.ext (funext fun _ =>
    Room.hom_ext (funext fun e => congrArg ULift.up (D_C e.down)) rfl))

/-- Every endpoint of this shape is admitted, including regions not
literally produced by C. -/
def Single (e : Equation labelQ S) : Prop := ∃ A, e.judgment.2 = (.arr A, .reg)

theorem single_map {T : Sig} (f : SigMap S T) (e : Equation labelQ S) (h : Single e) :
    Single (labelMap f e) := by
  obtain ⟨A,eq⟩ := h
  exact ⟨f.ty A, congrArg (fun a : S.LTy × S.CTy => (f.lty a.1, f.cty a.2)) eq⟩

def dispatchRoom (S : Sig) : Room :=
  ⟨{e : ULift.{1} (Equation labelQ S) // Single e.down}, B.categories.obj (op S),
    fun M e => (B.sem labelSem).Holds M e.val.down⟩

def dispatchInst : Inst where
  Sign := Sig
  I :=
    { obj := B.dispatchRoom
      map f := ⟨fun e => ⟨⟨labelMap f e.val.down⟩, single_map f _ e.property⟩,
        (B.sem labelSem).reduct f, fun M e => (B.labelInst.I.map f).sat M e.val⟩
      map_id S := Room.hom_ext (funext fun e =>
        Subtype.ext (congrArg ULift.up (labelAction.map_id e.val.down))) ((B.sem labelSem).reduct_id S)
      map_comp f g := Room.hom_ext (funext fun e =>
        Subtype.ext (congrArg ULift.up (labelAction.map_comp f g e.val.down)))
          ((B.sem labelSem).reduct_comp f g) }

/-- Include the single-result fragment without altering any model. -/
def includeDispatch : B.dispatchInst.CoHom B.labelInst where
  Φ := 𝟭 Sig
  ρ :=
    { app := fun _ => ⟨Subtype.val, 𝟭 _, fun _ _ => Iff.rfl⟩
      naturality := fun _ _ _ => Room.hom_ext rfl rfl }

def dispatchC : B.directInst.CoHom B.dispatchInst where
  Φ := 𝟭 Sig
  ρ :=
    { app := fun _ => ⟨fun e => ⟨⟨C e.down⟩, e.down.judgment.2, rfl⟩, 𝟭 _,
        fun M e => B.holds_restore M (single e.down)⟩
      naturality := fun _ _ f => Room.hom_ext
        (funext fun e => Subtype.ext (congrArg ULift.up (C_natural f e.down).symm)) rfl }

def dispatchD := B.includeDispatch.comp B.nativeD

theorem include_C : B.dispatchC.comp B.includeDispatch = B.nativeC := rfl

/-- The original impure C and D, after inlining and endpoint quotient,
are inverse on exactly the single-result region subinstitution. -/
def dispatchEquivalence : Iso (C := CoIns) B.directInst B.dispatchInst where
  hom := B.dispatchC
  inv := B.dispatchD
  hom_inv_id := B.retract
  inv_hom_id := Inst.CoHom.ext rfl (NatTrans.ext (funext fun _ =>
    Room.hom_ext (funext fun e =>
      Subtype.ext (congrArg ULift.up ((C_D_iff e.val.down).mpr e.property))) rfl))

end Silmaril.SSA.FreydInstitution.Models
