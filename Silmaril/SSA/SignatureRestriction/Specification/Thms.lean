module

public import Silmaril.SSA.SignatureRestriction.Specification.Defs
import Silmaril.Proofs.SSA.SignatureRestriction.Specification

/-! The strict X2 specification on a source ghost sort. -/

public section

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

theorem arg_eq (k : s.EOp) (a : TyDen (rebase h.base I.base) (s.esrc k)) :
    (hom).arg k a = elem (sortEq h I (s.esrc k) (h.esrc k).symm) a :=
  Proofs.arg_eq h I k a

theorem reply_eq (k : s.EOp) (x : I.ty (t.etrg (h.eop k))) :
    elem (sortEq h I (s.etrg k) (h.etrg k).symm) ((hom).ret k x) = x :=
  Proofs.reply_eq h I k x

theorem specification_contract (U : Spec I.toInterpretation (h.eop k)) (G : s.Ty) (e : h.ty G = U.G) :
    Contract h I hf hl (specification h I hf hl U G e) U :=
  Proofs.specification_contract h I hf hl U G e

theorem specification_valid (U : Spec I.toInterpretation (h.eop k)) (G : s.Ty) (e : h.ty G = U.G)
    {fr : Prop} (hv : U.Valid fr) :
    (specification h I hf hl U G e).Valid fr :=
  Proofs.specification_valid h I hf hl U G e hv

end SSA.SignatureRestriction
