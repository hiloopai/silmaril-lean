module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Erase.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/Erase.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}

namespace CTm

variable {Γ Δ : Ctx S} {ξ : Comp Γ} {ζ : Comp Δ} {l l₀ : S.LTy} {P : S.CTy}

theorem proof_er_ssubst (t : CTm T Γ ξ l P) (θ : CTm T Γ ξ l₀ (.lab l)) :
    (t.ssubst θ).er = t.er.ssubst θ.er := by
  induction t generalizing l₀ with
  | observe A Q r ih =>
    show (r.ssubst θ.wkG).er = r.er.ssubst θ.er
    rw [ih, er_wkG]
  | _ => simp_all [CTm.ssubst, CTm.er, ETm.ssubst, er_wk]

end CTm

end Ref

end SSA.Designated
