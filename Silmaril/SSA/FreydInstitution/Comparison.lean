module

public import Silmaril.SSA.FreydInstitution.Dispatch

/-! # Commuting squares with the existing linked Freyd comorphisms -/

@[expose] public section
namespace Silmaril.SSA.FreydInstitution

open CategoryTheory Opposite _root_.SSA CalculusInstitution Silmaril.Logic.Institution

universe w v u i
variable {H : Type i} {b : H → World.{w,v,u}}

namespace Models

variable (B : Models b)

/-- Quotient both endpoints, then inline the local link in the target vocabulary. -/
def projectDirect : (B.sem (Freyd.iter .imp)).inst.CoHom B.directInst :=
  (Semantics.comorphism (B.sem (Freyd.iter .imp)) (B.sem directSem)
    (fun _ => quoteDirect) (𝟙 _) (fun _ _ _ => Iff.rfl)).comp
    (directAction.comorphism (B.sem directSem) B.direct_inline)

def projectLabel : (B.sem Freyd.lab).inst.CoHom B.labelInst :=
  (Semantics.comorphism (B.sem Freyd.lab) (B.sem labelSem)
    (fun _ => quoteLabel) (𝟙 _) (fun _ _ _ => Iff.rfl)).comp
    (labelAction.comorphism (B.sem labelSem) B.label_inline)

end Models

variable {S : Sig}

theorem inline_C (p : Sentence (direct .imp) S) :
    quoteLabel (Freyd.inlineLab (p.translate toLabel)) = C (quoteDirect (Freyd.inlineIter p)) :=
  C_natural p.link (quoteDirect p.equation)

theorem inline_D (p : Sentence labels S) :
    quoteDirect (Freyd.inlineIter (p.translate toDirect)) = D (quoteLabel (Freyd.inlineLab p)) :=
  (D_map p.link (quoteLabel p.equation)).symm

variable (b)

/-- Equality of comorphisms, including their natural transformations
on the entire category of interpretations. -/
theorem freyd_C :
    (Freyd.C b .imp).comp (family b).projectLabel =
      (family b).projectDirect.comp (family b).nativeC :=
  Inst.CoHom.ext rfl (NatTrans.ext (funext fun _ =>
    Room.hom_ext (funext fun p => congrArg ULift.up (inline_C p)) rfl))

theorem freyd_D :
    (Freyd.D b).comp (family b).projectDirect =
      (family b).projectLabel.comp (family b).nativeD :=
  Inst.CoHom.ext rfl (NatTrans.ext (funext fun _ =>
    Room.hom_ext (funext fun p => congrArg ULift.up (inline_D p)) rfl))

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
  (K : H → IndexedElgotFreyd.{w} V)

theorem freyd_CIsos :
    (Freyd.CIsos K .imp).comp (isos K).projectLabel =
      (isos K).projectDirect.comp (isos K).nativeC :=
  Inst.CoHom.ext rfl (NatTrans.ext (funext fun _ =>
    Room.hom_ext (funext fun p => congrArg ULift.up (inline_C p)) rfl))

theorem freyd_DIsos :
    (Freyd.DIsos K).comp (isos K).projectDirect =
      (isos K).projectLabel.comp (isos K).nativeD :=
  Inst.CoHom.ext rfl (NatTrans.ext (funext fun _ =>
    Room.hom_ext (funext fun p => congrArg ULift.up (inline_D p)) rfl))

end Silmaril.SSA.FreydInstitution
