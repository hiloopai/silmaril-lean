module

public import Silmaril.SSA.SignatureRestriction.Contracts.Thms

/-! The strict X2 specification on a source ghost sort. -/

@[expose] public section

namespace SSA.SignatureRestriction

open Nom Designated.Ref
open SSA.Ref (TyDen EnvDen rebase)

variable {𝔸 W : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  {s t : Sig} {B : s.BaseDes} {C : t.BaseDes} {N : s.ThrDes}
  (h : Sig.Hom s t) (I : Designated.Ref.Model 𝔸 C W)
  (hf : h.eop B.flip.op = C.flip.op) (hl : h.base B.loc = C.loc)

local notation "I₀" => reduct h I hf hl
local notation "hom" => h.actHom (𝔸 := 𝔸) I.base

variable {k : s.EOp}

/-- A mapped source sort may be propositionally equal to the target sort. -/
theorem sortEq (A : s.Ty) {D : t.Ty} (e : h.ty A = D) :
    tyObj (𝔸 := 𝔸) (rebase h.base I.base) A = tyObj I.base D :=
  (tyEq h I.base A).trans (congrArg (tyObj I.base) e)

/-- Pull back a value-indexed specification. The target ghost sort needs a
preimage here. For independent ghost sorts use `Contract` instead. -/
def specification (U : Spec I.toInterpretation (h.eop k)) (G : s.Ty) (e : h.ty G = U.G) :
    Spec (I₀).toInterpretation k where
  G := G
  pre a b := U.pre ((hom).arg k a) (elem (sortEq h I G e) b)
  post a b x := U.post ((hom).arg k a) (elem (sortEq h I G e) b)
    (elem (sortEq h I _ (h.etrg k).symm) x)
  pre_smul π a b w hw := by
    erw [ActSig.Hom.arg_smul, elem_smul]
    exact U.pre_smul π _ _ w hw
  post_smul π a b x w hw := by
    erw [ActSig.Hom.arg_smul, elem_smul, elem_smul]
    exact U.post_smul π _ _ _ w hw

end SSA.SignatureRestriction
