module

public import Silmaril.SSA.RunEffects.Typing.Thms

/-! Both clauses of read-only invariance on runs, using Neel Krishnaswami's
lockset condition and Silmaril's frame theorem for run refinement. -/

public section

namespace SSA.RunEffects

open SSA.Designated SSA.Designated.Ref SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg A W] {I : Model A 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy}
  {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg} {P F' F : CAssn T Γ} {δ : Fx}

theorem Proofs.roInv (hw : NomSepAlg.W1 A W)
    (lk : (∀ γ, NoLockset (F'.sat γ)) ∨ ∀ γ e, NoLockset (L.at γ e))
    (h : Reg .part L r P δ) (ro : δ.ro) (φ : Fx) :
    Reg .part (((L.and F').star F).seq φ) r ((P.and F').star F) (δ.both φ) := by
  have valid := scRuns_roInv_leRet (F := F) hw lk h.1
    (fun γ q hq D hd hk => (h.2 .ro ro γ q hq D hd hk).1) φ
  refine ⟨valid, fun π hπ γ q hq D hd hk => ?_⟩
  obtain ⟨hδ, hφ⟩ := Fx.has_both.mp hπ
  have v := valid γ q hq D hd hk
  obtain ⟨a, f, ⟨ha, _⟩, _, hj⟩ := hq
  have hka := (supp_left_of_join hw hj).trans hk
  have bound := (h.2 .ro ro γ a ha D hd hka).1
  have tag := (h.2 π hδ γ a ha D hd hka).2
  refine ⟨(Ro.frame hw T.sem_smul bound hj.1).holds π, ?_⟩
  apply Pool.ValidRuns.conseq (Pool.ValidRuns.inter v (tag.frame hw T.sem_smul hj.1))
    (fun _ y hy => ?_) (fun _ => subset_rfl)
  obtain ⟨post, _, _, _, fx⟩ := hy
  refine ⟨post, ?_⟩
  rw [LTyR.fx_seq_apply, LTyR.fx_star, LTyR.fx_and]
  exact Fx.has_both.mpr ⟨fx, hφ⟩

end SSA.RunEffects
