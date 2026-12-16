module

public import Silmaril.SSA.KrishnaswamiGuarded.Conc.Erase.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/Erase.lean
   Revision 899e2461a94d6d3108c5cbcc73d59fafacb5d69e. See docs/ssa/ssa-v2/krishnaswami-guarded.md. -/

public section

namespace SSA.Guarded

open _root_.SSA.Ref

open Nom SepAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I.toInterpretation}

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

end SSA.Guarded
