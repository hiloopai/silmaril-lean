module

public import Silmaril.SSA.SignatureRestriction.Den.Thms
public import Silmaril.SSA.SignatureRestriction.Safety.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.LePool.Thms

/-! Exit assertions at the mapped signature. -/

@[expose] public section

namespace SSA.SignatureRestriction

open Nom Designated.Ref
open SSA.Ref (TyDen EnvDen rebase)

variable {𝔸 W : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  {s t : Sig} {B : s.BaseDes} {C : t.BaseDes} {N : s.ThrDes}
  (h : Sig.Hom s t) (I : Designated.Ref.Model 𝔸 C W)
  (hf : h.eop B.flip.op = C.flip.op) (hl : h.base B.loc = C.loc)

variable (T : ThrModel I.toInterpretation (h.thr N))
  {Γ : Ctx s} {ξ : Comp Γ} {L : s.LTy} {P : s.CTy}

local notation "I₀" => reduct h I hf hl
local notation "T₀" => threads h I hf hl T

open scoped ProdAlg

/-- Transport every exit assertion. Keep the predicate summary on each arrow. -/
def label : {L : s.LTy} → LTyR (T₀).parts Γ L → LTyR T.parts (h.ctx Γ) (h.lty L)
  | _, .arr A H φ => .arr (h.ty A) (pre h I hf hl T H) φ
  | _, .prod R S => .prod (label R) (label S)
  | _, .top => .top

end SSA.SignatureRestriction
