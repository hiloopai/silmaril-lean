module

public import Silmaril.SSA.FreydInstitution.Models

import Silmaril.Proofs.SSA.FreydInstitution.Models

@[expose] public section
namespace Silmaril.SSA.FreydInstitution.Models

open CategoryTheory Opposite _root_.SSA Silmaril.SSA.CalculusInstitution

universe w v u i
variable {H : Type i} {b : H → World.{w,v,u}} (B : Models b) {S : Sig}

theorem sat_view {L : Language.{1,0,0} Sig} (F : Freyd.Fragment.{w,v,u,w} L)
    (p : Sentence L S) (M : B.categories.obj (op S)) :
    ((B.sem F).room S).Sat M p ↔ ((F.inFamily b).room S).Sat ⟨B.view M⟩ p :=
  Proofs.SSA.FreydInstitution.sat_view B F p M

theorem direct_inline (S : Sig) (p : Sentence directQ S) (M : B.categories.obj (op S)) :
    ((B.sem directSem).room S).Sat M p ↔ (B.sem directSem).Holds M (directAction.inline p) :=
  Proofs.SSA.FreydInstitution.direct_inline B S p M

theorem label_inline (S : Sig) (p : Sentence labelQ S) (M : B.categories.obj (op S)) :
    ((B.sem labelSem).room S).Sat M p ↔ (B.sem labelSem).Holds M (labelAction.inline p) :=
  Proofs.SSA.FreydInstitution.label_inline B S p M

theorem encoded_inline (S : Sig) (p : Sentence encoded S) (M : B.categories.obj (op S)) :
    ((B.sem encodedSem).room S).Sat M p ↔ (B.sem encodedSem).Holds M (encodedAction.inline p) :=
  Proofs.SSA.FreydInstitution.encoded_inline B S p M

open Silmaril.Logic.Institution

/-- Lifted native sentences, in the same universe as linked equations. -/
def directInst : Inst := directAction.inst (B.sem directSem) B.direct_inline
def labelInst : Inst := labelAction.inst (B.sem labelSem) B.label_inline
def encodedInst : Inst := encodedAction.inst (B.sem encodedSem) B.encoded_inline

/-- D retaining the exit and label shape. -/
def encode : B.labelInst.CoHom B.encodedInst where
  Φ := 𝟭 Sig
  ρ :=
    { app := fun S => ⟨fun e => ⟨equations S e.down⟩, 𝟭 _, fun M e => B.holds_equations M e.down⟩
      naturality := fun _ _ f =>
        Room.hom_ext (funext fun e => congrArg ULift.up (equations_natural f e.down)) rfl }

theorem holds_restore (M : B.categories.obj (op S)) (e : Equation encoded S) :
    (B.sem labelSem).Holds M ((equations S).symm e) ↔ (B.sem encodedSem).Holds M e := by
  rw [← B.holds_equations, Equiv.apply_symm_apply]

theorem restore_map {T : Sig} (f : SigMap S T) (e : Equation encoded S) :
    (equations T).symm (encodedMap f e) = labelMap f ((equations S).symm e) := by
  apply (equations T).injective
  rw [Equiv.apply_symm_apply, equations_natural, Equiv.apply_symm_apply]

def decode : B.encodedInst.CoHom B.labelInst where
  Φ := 𝟭 Sig
  ρ :=
    { app := fun S => ⟨fun e => ⟨(equations S).symm e.down⟩, 𝟭 _, fun M e => B.holds_restore M e.down⟩
      naturality := fun _ _ f =>
        Room.hom_ext (funext fun e => congrArg ULift.up (restore_map f e.down)) rfl }

/-- Isomorphism in the category of institutions and comorphisms.
The model functors in both directions are identities. -/
def equivalence : Iso (C := CoIns) B.labelInst B.encodedInst where
  hom := B.encode
  inv := B.decode
  hom_inv_id := Inst.CoHom.ext rfl (NatTrans.ext (funext fun S =>
    Room.hom_ext (funext fun e => congrArg ULift.up ((equations S).symm_apply_apply e.down)) rfl))
  inv_hom_id := Inst.CoHom.ext rfl (NatTrans.ext (funext fun S =>
    Room.hom_ext (funext fun e => congrArg ULift.up ((equations S).apply_symm_apply e.down)) rfl))

end Silmaril.SSA.FreydInstitution.Models
