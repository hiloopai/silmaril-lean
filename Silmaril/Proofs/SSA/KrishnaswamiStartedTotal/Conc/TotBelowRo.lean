module

public import Silmaril.SSA.KrishnaswamiStartedTotal.Conc.TotBelow.Thms
public import Silmaril.SSA.KrishnaswamiStartedTotal.Thread.PoolStartPart.Thms
public import Silmaril.SSA.KrishnaswamiTotalClosures.Conc.TotBelowRo.Thms
public import Silmaril.SSA.KrishnaswamiFrameRuns.Thread.PoolLeRFrameRuns.Thms

/-!
**Neel Krishnaswami**, SSA-v2, `lean/SSA/SC/Conc/TotBelowRo.lean` at `5f8fd950` and `99f14096`.
See the [notice](../../../../../NOTICES/KrishnaswamiSSA/README.md) and
[version guide](../../../../../docs/ssa/ssa-v2/krishnaswami-started-total.md).
-/

public section

namespace SSA.V5f8fd950.Ref

open _root_.SSA.Designated _root_.SSA.Designated.Ref _root_.SSA.Designated.SC
open _root_.SSA.Ref
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}
  {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg} {P F F' : CAssn T Γ}

theorem proof_scTotCl_roInv_of_ends (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ γ e, SSA.NoLockset (L.at γ e))
    (hst : ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸,
      Pool.HasStart I.sig (I.lab l) T.sem D q.1)
    (hv : (scTotCl T).ValidReg L r P)
    (hro : ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
      ∃ x : I.lab l, Pool.LeRet I.Mt T.sem D (r.den γ) (Tree.ret x) q.1)
    (φ : Fx) : (scTotCl T).ValidReg (((L.and F').star F).seq φ) r ((P.and F').star F) :=
  fun γ (q : LPart 𝔸 W T.Fml) hq D hD hqD => by
  change supp (𝔸 := 𝔸) q.1 ⊆ D at hqD
  change q ∈ _ at hq
  obtain ⟨q₁, f, ⟨hP, hF'⟩, hf, hj⟩ := hq
  have hq₁D : supp (𝔸 := 𝔸) q₁.1 ⊆ D := (supp_left_of_join hW1 hj).trans hqD
  have h1 := scTotCl_safe_validP (hv γ q₁ hP D hD hq₁D)
  obtain ⟨x, hx⟩ := hro γ q₁ hP D hD hq₁D
  have hm := roInv_mem_post (hL γ x) (hst γ q₁ hP D) h1 hx hF' hf hj φ
  refine scTotCl_sub_leRet hW1 hqD (SSA.SC.Pool.LeRet.frame_runs hW1 T.sem_smul hx hj.1) ?_
  exact scTot_validAt_cl (s := D) (A := {q})
    (fun ρ hρ D' hD' hK => by
      obtain rfl : ρ = q := hρ
      exact scTot_ret (hx.supp_ret.trans hD') hK hm) q rfl D subset_rfl hqD

end SSA.V5f8fd950.Ref

namespace SSA.V99f14096.Ref

open _root_.SSA.Designated _root_.SSA.Designated.Ref _root_.SSA.Designated.SC
open _root_.SSA.Ref hiding scTotCl scTotCl_safe_validP scTotCl_sub_leRet scTot_validAt_cl
open _root_.SSA.V5f8fd950.Ref (scTotCl scTotCl_safe_validP scTotCl_sub_leRet scTot_validAt_cl)
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}
  {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg} {P F F' : CAssn T Γ}

theorem proof_scTotCl_roInv_of_ends (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ γ e, SSA.NoLockset (L.at γ e))
    (hv : (scTotCl T).ValidReg L r P)
    (hro : ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
      Pool.HasStart I.sig (I.lab l) T.sem D q.1 →
      ∃ x : I.lab l, Pool.LeRet I.Mt T.sem D (r.den γ) (Tree.ret x) q.1)
    (φ : Fx) : (scTotCl T).ValidReg (((L.and F').star F).seq φ) r ((P.and F').star F) :=
  fun γ (q : LPart 𝔸 W T.Fml) hq D hD hqD => by
  change supp (𝔸 := 𝔸) q.1 ⊆ D at hqD
  change q ∈ _ at hq
  obtain ⟨q₁, f, ⟨hP, hF'⟩, hf, hj⟩ := hq
  have hq₁D : supp (𝔸 := 𝔸) q₁.1 ⊆ D := (supp_left_of_join hW1 hj).trans hqD
  have hs1 := hv γ q₁ hP D hD hq₁D
  by_cases hst : Pool.HasStart I.sig (I.lab l) T.sem D q₁.1
  · have h1 := scTotCl_safe_validP hs1
    obtain ⟨x, hx⟩ := hro γ q₁ hP D hD hq₁D hst
    have hm := roInv_mem_post (hL γ x) hst h1 hx hF' hf hj φ
    refine scTotCl_sub_leRet hW1 hqD (SSA.SC.Pool.LeRet.frame_runs hW1 T.sem_smul hx hj.1) ?_
    exact scTot_validAt_cl (s := D) (A := {q})
      (fun ρ hρ D' hD' hK => by
        obtain rfl : ρ = q := hρ
        exact scTot_ret (hx.supp_ret.trans hD') hK hm) q rfl D subset_rfl hqD
  · intro m O _
    obtain ⟨m₁, O₁, ha₁⟩ := exists_allows q₁.2
    have hns : ¬ Pool.HasStart I.sig (I.lab l) T.sem D q.1 := fun h => hst (Vf103e7f4.SC.Pool.HasStart.of_join h hj.1)
    exact V5f8fd950.SC.Pool.TotCl.of_not_hasStart
      (Pool.ValidRuns.of_not_hasStart hns (hs1 m₁ O₁ ha₁).validRuns.sup) hns

end SSA.V99f14096.Ref
