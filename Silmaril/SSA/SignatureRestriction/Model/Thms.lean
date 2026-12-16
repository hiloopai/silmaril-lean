module

public import Silmaril.SSA.SignatureRestriction.Model.Defs
import Silmaril.Proofs.SSA.SignatureRestriction.Model

/-! The typed and full ghost machines commute with restriction. -/

public section

namespace SSA.SignatureRestriction

open Nom Designated.Ref
open SSA.Ref (TyDen EnvDen rebase)

variable {𝔸 W : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  {s t : Sig} {B : s.BaseDes} {C : t.BaseDes} {N : s.ThrDes}
  (h : Sig.Hom s t) (I : Designated.Ref.Model 𝔸 C W)
  (hf : h.eop B.flip.op = C.flip.op) (hl : h.base B.loc = C.loc)

local notation "I₀" => reduct h I hf hl
local notation "f" => actions h I hf hl

theorem observable (A : s.Ty) (P : Fam 𝔸 ((I₀).ty A) W) :
    (I₀).Observable A P ↔ I.Observable (h.ty A) (family (tyEq h I.base A) P) :=
  Proofs.observable h I hf hl A P

theorem actionReplies : (f).RetBij :=
  Proofs.actionReplies h I hf hl

theorem fullMachine : (I₀).M = I.M.restrict f :=
  Proofs.fullMachine h I hf hl

theorem threadMachine : (I₀).Mt = I.Mt.restrict f :=
  Proofs.threadMachine h I hf hl

end SSA.SignatureRestriction
