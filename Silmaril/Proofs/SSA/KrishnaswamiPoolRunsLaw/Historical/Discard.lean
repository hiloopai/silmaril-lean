module

public import Silmaril.SSA.KrishnaswamiPoolRunsLaw.Historical.Discard.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqPoolRunsLaw.lean
   Revision 3e4adae77e3afa317270ccc6437a6a327a5cf402.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-pool-runs-law.md. -/

public section

namespace SSA.Designated.Ref

open _root_.SSA.Ref _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W}

variable {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}

theorem PoolLawProofs.historical (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) {𝓔 : CEffAlg T} (h : SSA.V3e4adae.Ref.PoolRoLawsTrees T) : PoolRoLawsOrder T 𝓔 where
  discard {Γ ξ l L A P Q c ε₀} r hd hro hv hv' := fun γ q hq D hD hqD => by
    have s1 := validRuns_any (hv γ q hq D hD hqD)
    have s2 := validRuns_any (hv' γ q hq D hD hqD)
    rw [den_seq_wk] at s1 ⊢
    exact h.discard hqD ((CTm.supports_den c γ).mono (Finset.coe_subset.2 hD))
      (hd.2 .ro (𝓔.has_fx.2 hro) γ q hq D hD hqD).2
      (CValidRegT.not_diverges_cut hE hI hW1 hd.1 hq hD hqD) s1 s2
  duplicate {Γ ξ l L A P Q c ε₀} r hd hro hv hv' := fun γ q hq D hD hqD => by
    have s1 := validRuns_any (hv γ q hq D hD hqD)
    have s2 := validRuns_any (hv' γ q hq D hD hqD)
    rw [den_seq_seq] at s1 ⊢
    rw [den_seq_diag] at s2 ⊢
    exact h.duplicate (r := fun a b => r.den (((γ, a), b) : I.env (A :: A :: Γ))) hqD
      ((CTm.supports_den c γ).mono (Finset.coe_subset.2 hD))
      (funSupports_ccont₂ r γ id id (fun _ _ => rfl) (fun _ _ => rfl) hD)
      (hd.2 .ro (𝓔.has_fx.2 hro) γ q hq D hD hqD).2 s1 s2
  commuteRo {Γ ξ l L A B P Q₁ Q₂ c₁ c₂ ε₁ ε₂} r hd₁ hro₁ hd₂ hro₂ hv hv' :=
    fun γ q hq D hD hqD => by
    have s1 := validRuns_any (hv γ q hq D hD hqD)
    have s2 := validRuns_any (hv' γ q hq D hD hqD)
    rw [den_seq_seq] at s1 ⊢
    rw [den_seq_seq_swap] at s2 ⊢
    exact h.commuteRo (r := fun a b => r.den (((γ, a), b) : I.env (B :: A :: Γ))) hqD
      ((CTm.supports_den c₁ γ).mono (Finset.coe_subset.2 hD))
      ((CTm.supports_den c₂ γ).mono (Finset.coe_subset.2 hD))
      (funSupports_ccont₂ r γ id id (fun _ _ => rfl) (fun _ _ => rfl) hD)
      (hd₁.2 .ro (𝓔.has_fx.2 hro₁) γ q hq D hD hqD).2
      (hd₂.2 .ro (𝓔.has_fx.2 hro₂) γ q hq D hD hqD).2 s1 s2

end SSA.Designated.Ref
