module

public import Silmaril.SSA.KrishnaswamiValidity.Conc.MetaInv.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.MetaGen.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaInv.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {Γ : Ctx S} {ξ : Comp Γ}

/-! ### Renamings, composed -/

theorem Interpretation.renEnv_comp {Γ Δ Θ : Ctx S} (ρ : Ren Γ Δ) (ρ' : Ren Δ Θ) (θ : I.env Θ) :
    I.renEnv ρ (I.renEnv ρ' θ) = I.renEnv (ρ.comp ρ') θ :=
  I.env_ext fun A x => by rw [I.var_renEnv, I.var_renEnv, I.var_renEnv]; rfl

theorem Assn.ren_ren {Γ Δ Θ : Ctx S} (P : Assn I Γ) (ρ : Ren Γ Δ) (ρ' : Ren Δ Θ) :
    (P.ren ρ).ren ρ' = P.ren (ρ.comp ρ') :=
  Assn.ext fun θ => by
    show P.sat (I.renEnv ρ (I.renEnv ρ' θ)) = P.sat (I.renEnv (ρ.comp ρ') θ)
    rw [I.renEnv_comp]

variable {T : ThrModel I 𝒩} {𝓔 : CEffAlg T} {Sg : Specs I} {Ax : CAx T}

/-- `∃y. Q`, for the variable `y` under the newest one. -/
def Assn.exUnder {A Y : S.Ty} (Q : Assn I (A :: Y :: Γ)) : Assn I (A :: Γ) :=
  (Q.map (fun γ : I.env (Y :: A :: Γ) => ((γ.1.1, γ.2), γ.1.2)) fun _ _ => rfl).ex

/-- `∃y. Q`, for the variable `y` under the two newest. -/
def Assn.exUnder₂ {A B Y : S.Ty} (Q : Assn I (B :: A :: Y :: Γ)) : Assn I (B :: A :: Γ) :=
  (Q.map (fun γ : I.env (Y :: B :: A :: Γ) => (((γ.1.1.1, γ.2), γ.1.1.2), γ.1.2))
    fun _ _ => rfl).ex

end Ref

end SSA.Designated
