module

public import Silmaril.SSA.FreydInstitution.Institutions

/-! # Encode locally and retain the link, or substitute and encode natively -/

@[expose] public section
namespace Silmaril.SSA.FreydInstitution.Models

open CategoryTheory _root_.SSA CalculusInstitution Silmaril.Logic.Institution

universe w v u i
variable {H : Type i} {b : H → World.{w,v,u}} (B : Models b)

def linkedEncode : (B.sem labelSem).inst.CoHom (B.sem encodedSem).inst :=
  Semantics.comorphism _ _ (fun S => equations S) (𝟙 _) (fun _ => B.holds_equations)

def linkedDecode : (B.sem encodedSem).inst.CoHom (B.sem labelSem).inst :=
  Semantics.comorphism _ _ (fun S => (equations S).symm) (𝟙 _) (fun _ => B.holds_restore)

/-- Both inverse laws already hold with the original local signature and link. -/
def linkedEquivalence : Iso (C := CoIns) (B.sem labelSem).inst (B.sem encodedSem).inst where
  hom := B.linkedEncode
  inv := B.linkedDecode
  hom_inv_id := Inst.CoHom.ext rfl (NatTrans.ext (funext fun _ =>
    Room.hom_ext (funext fun p => congrArg (Sentence.mk p.source p.link)
      ((equations p.source).symm_apply_apply p.equation)) rfl))
  inv_hom_id := Inst.CoHom.ext rfl (NatTrans.ext (funext fun _ =>
    Room.hom_ext (funext fun p => congrArg (Sentence.mk p.source p.link)
      ((equations p.source).apply_symm_apply p.equation)) rfl))

theorem encode_inline :
    B.linkedEncode.comp (encodedAction.comorphism (B.sem encodedSem) B.encoded_inline) =
      (labelAction.comorphism (B.sem labelSem) B.label_inline).comp B.encode :=
  Inst.CoHom.ext rfl (NatTrans.ext (funext fun _ =>
    Room.hom_ext (funext fun p => congrArg ULift.up (equations_natural p.link p.equation).symm) rfl))

theorem decode_inline :
    B.linkedDecode.comp (labelAction.comorphism (B.sem labelSem) B.label_inline) =
      (encodedAction.comorphism (B.sem encodedSem) B.encoded_inline).comp B.decode :=
  Inst.CoHom.ext rfl (NatTrans.ext (funext fun _ =>
    Room.hom_ext (funext fun p => congrArg ULift.up (restore_map p.link p.equation).symm) rfl))

end Silmaril.SSA.FreydInstitution.Models
