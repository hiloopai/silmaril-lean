module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.MetaInv.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaGen.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaInv.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {Γ : Ctx S}

/-! ### Renamings, composed -/

theorem ModelD16.renEnv_comp {Γ Δ Θ : Ctx S} (ρ : Ren Γ Δ) (ρ' : Ren Δ Θ) (θ : I.env Θ) :
    I.renEnv ρ (I.renEnv ρ' θ) = I.renEnv (ρ.comp ρ') θ :=
  I.env_ext fun A x => by rw [I.var_renEnv, I.var_renEnv, I.var_renEnv]; rfl

theorem AssnD16.ren_ren {Γ Δ Θ : Ctx S} (P : AssnD16 I Γ) (ρ : Ren Γ Δ) (ρ' : Ren Δ Θ) :
    (P.ren ρ).ren ρ' = P.ren (ρ.comp ρ') :=
  AssnD16.ext fun θ => by
    show P.sat (I.renEnv ρ (I.renEnv ρ' θ)) = P.sat (I.renEnv (ρ.comp ρ') θ)
    rw [I.renEnv_comp]

variable {T : ThrModelD16 I} {𝓔 : CEffAlgD16 T} {Sg : SpecsD16 I} {Ax : CAxD16 T}

/-- `∃y. Q`, for the variable `y` under the newest one. -/
def AssnD16.exUnder {A Y : S.Ty} (Q : AssnD16 I (A :: Y :: Γ)) : AssnD16 I (A :: Γ) :=
  (Q.map (fun γ : I.env (Y :: A :: Γ) => ((γ.1.1, γ.2), γ.1.2)) fun _ _ => rfl).ex

/-- `∃y. Q`, for the variable `y` under the two newest. -/
def AssnD16.exUnder₂ {A B Y : S.Ty} (Q : AssnD16 I (B :: A :: Y :: Γ)) : AssnD16 I (B :: A :: Γ) :=
  (Q.map (fun γ : I.env (Y :: B :: A :: Γ) => (((γ.1.1.1, γ.2), γ.1.1.2), γ.1.2))
    fun _ _ => rfl).ex

end Ref

end SSA
