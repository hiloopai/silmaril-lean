module

public import Silmaril.SSA.KrishnaswamiInterpErasure.Conc.Erase.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/Erase.lean
   Revision 69b13850639d9ae365ce4f883ed3627b6c9ebc0f. See docs/ssa/ssa-v2/krishnaswami-interp-erasure.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩}

namespace CTm

variable {Γ Δ : Ctx S} {ξ : Comp Γ} {ζ : Comp Δ} {l l₀ : S.LTy} {P : S.CTy}

theorem proof_erased_ssubst (t : CTm T Γ ξ l P) (θ : CTm T Γ ξ l₀ (.lab l)) :
    (t.ssubst θ).erased = t.erased.ssubst θ.erased := by
  induction t generalizing l₀ with
  | observe A Q r ih =>
    show (r.ssubst θ.wkG).erased = r.erased.ssubst θ.erased
    rw [ih, erased_wkG]
  | _ => simp_all [CTm.ssubst, CTm.erased, ETm.ssubst, erased_wk]

end CTm

end Ref

end SSA.Designated
