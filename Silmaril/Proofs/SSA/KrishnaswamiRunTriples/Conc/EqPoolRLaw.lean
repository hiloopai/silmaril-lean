module

public import Silmaril.SSA.KrishnaswamiRunTriples.Conc.EqPoolRGoals.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqPoolRoCutLaw.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.LePoolR.Thms
public import Silmaril.SSA.KrishnaswamiRunTriples.Thread.PoolRoCutR.Thms
public import Silmaril.SSA.KrishnaswamiRunTriples.Conc.EqPoolRoCut.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqPoolRLaw.lean
   Revision 1437ced5a34f59ff638b18c8e1dd785e2d748ac7. See docs/ssa/ssa-v2/krishnaswami-run-triples.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}

section Laws

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hnb : ∀ a w, I.mach.step a w ≠ some ∅) (hL : ∀ a, I.mach.LocalAct a)

section Six

include hE hI hW1 hnb hL

theorem proof_poolEqAtR_observe {L : LTyR T.parts Γ l} {A : S.Ty} {P : Assn I.toInterpretation (A :: Γ)}
    {R : CAssn T Γ}
    (e : Tm S .pure Γ A) (r : CTm T (A :: Γ) ξ.g l .reg)
    (hf : ∀ γ, (R.sat γ).Nonempty → (P.fam γ).Functional)
    (hR : R.Entails ((liftA T (P.subst e)).star .top))
    (hv : CValidReg L (.observe A P r) R) (hv' : CValidReg L (r.gsubst₁ e) R) :
    PoolEqAtR (.observe A P r) (r.gsubst₁ e) R :=
  AgreeAt.poolEqAtR hE hI hW1 hnb hL (agreeAt_observe hW1 e r hf hR) hv hv'

theorem proof_poolEqAtR_observeDiscard {L : LTyR T.parts Γ l} {A : S.Ty}
    (P : Assn I.toInterpretation (A :: Γ))
    {R : CAssn T Γ} (r : CTm T Γ ξ l .reg)
    (hv : CValidReg L (.observe A P r.wkG) R) (hv' : CValidReg L r R) :
    PoolEqAtR (.observe A P r.wkG) r R :=
  AgreeAt.poolEqAtR hE hI hW1 hnb hL (agreeAt_observeDiscard hW1 P r) hv hv'

theorem _root_.SSA.Designated.SC.PoolEqAtR.proof_discard {L : LTyR T.parts Γ l} {A : S.Ty} {P : CAssn T Γ}
    {Lc : LTyR T.parts Γ (.arr A)} {c : CTm T Γ ξ (.arr A) .reg} (r : CTm T Γ ξ l .reg)
    (hro : CRoReg c P) (htot : CValidRegT Lc c P)
    (hv : CValidReg L (.slet (.lam r.wk) c) P) (hv' : CValidReg L r P) :
    PoolEqAtR (.slet (.lam r.wk) c) r P := fun γ q hq D hD hqD => by
  have s1 := safeD_univ (hv γ q hq D hD hqD)
  have s2 := safeD_univ (hv' γ q hq D hD hqD)
  rw [den_seq_wk] at s1 ⊢
  have eq := Pool.EquivR.discard_ro hW1 (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1)
    (Model.mt_persAct hL hW1) T.sem_smul (Model.mt_not_blocked hnb) (fun _ _ _ => subset_rfl) hqD
    ((CTm.supports_den c γ).mono (Finset.coe_subset.2 hD)) (hro γ q hq D hD hqD)
    (CValidRegT.not_diverges_cut hE hI hW1 htot hq hD hqD) s1 s2
  exact ⟨⟨eq.1.shows, eq.1.stuck⟩, ⟨eq.2.shows, eq.2.stuck⟩⟩

theorem _root_.SSA.Designated.SC.PoolEqAtR.proof_duplicate {L : LTyR T.parts Γ l} {A : S.Ty} {P : CAssn T Γ}
    {c : CTm T Γ ξ (.arr A) .reg} (r : CTm T (A :: A :: Γ) ξ.c.c l .reg) (hro : CRoReg c P)
    (hv : CValidReg L (.slet (.lam (.slet (.lam r) c.wk)) c) P)
    (hv' : CValidReg L (.slet (.lam (r.subst₁ (.var .z))) c) P) :
    PoolEqAtR (.slet (.lam (.slet (.lam r) c.wk)) c) (.slet (.lam (r.subst₁ (.var .z))) c) P :=
  fun γ q hq D hD hqD => by
  have s1 := safeD_univ (hv γ q hq D hD hqD)
  have s2 := safeD_univ (hv' γ q hq D hD hqD)
  rw [den_seq_seq] at s1 ⊢
  rw [den_seq_diag] at s2 ⊢
  have eq := Pool.EquivR.duplicate_ro hW1 (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1)
    (Model.mt_persAct hL hW1) T.sem_smul (Model.mt_not_blocked hnb) (fun _ _ _ => subset_rfl) hqD
    (r := fun a b => r.den (((γ, a), b) : I.env (A :: A :: Γ)))
    ((CTm.supports_den c γ).mono (Finset.coe_subset.2 hD))
    (funSupports_ccont₂ r γ id id (fun _ _ => rfl) (fun _ _ => rfl) hD) (hro γ q hq D hD hqD)
    s1 s2
  exact ⟨⟨eq.1.shows, eq.1.stuck⟩, ⟨eq.2.shows, eq.2.stuck⟩⟩

theorem _root_.SSA.Designated.SC.PoolEqAtR.proof_commuteRo {L : LTyR T.parts Γ l} {A B : S.Ty} {P : CAssn T Γ}
    {c₁ : CTm T Γ ξ (.arr A) .reg} {c₂ : CTm T Γ ξ (.arr B) .reg}
    (r : CTm T (B :: A :: Γ) ξ.c.c l .reg)
    (hro₁ : CRoReg c₁ P) (hro₂ : CRoReg c₂ P)
    (hv : CValidReg L (.slet (.lam (.slet (.lam r) c₂.wk)) c₁) P)
    (hv' : CValidReg L (.slet (.lam (.slet (.lam (r.ren MRen.swap9BA)) c₁.wk)) c₂) P) :
    PoolEqAtR (.slet (.lam (.slet (.lam r) c₂.wk)) c₁)
      (.slet (.lam (.slet (.lam (r.ren MRen.swap9BA)) c₁.wk)) c₂) P := fun γ q hq D hD hqD => by
  have s1 := safeD_univ (hv γ q hq D hD hqD)
  have s2 := safeD_univ (hv' γ q hq D hD hqD)
  rw [den_seq_seq] at s1 ⊢
  rw [den_seq_seq_swap] at s2 ⊢
  have eq := Pool.EquivR.commute_ro hW1 (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1)
    (Model.mt_persAct hL hW1) T.sem_smul (Model.mt_not_blocked hnb) (fun _ _ _ => subset_rfl) hqD
    (r := fun a b => r.den (((γ, a), b) : I.env (B :: A :: Γ)))
    ((CTm.supports_den c₁ γ).mono (Finset.coe_subset.2 hD))
    ((CTm.supports_den c₂ γ).mono (Finset.coe_subset.2 hD))
    (funSupports_ccont₂ r γ id id (fun _ _ => rfl) (fun _ _ => rfl) hD) (hro₁ γ q hq D hD hqD)
    (hro₂ γ q hq D hD hqD) s1 s2
  exact ⟨⟨eq.1.shows, eq.1.stuck⟩, ⟨eq.2.shows, eq.2.stuck⟩⟩

end Six

variable {𝓔 : CEffAlg T}

include hnb

theorem proof_poolRoLawsR : PoolRoLawsR T (EffSem.std hE hI hW1 hL) 𝓔 where
  discard r hd hro hv hv' :=
    PoolEqAtR.proof_discard hE hI hW1 hnb hL r (CEffReg.roReg hd.2 (𝓔.has_fx.2 hro)) hd.1 hv hv'
  duplicate r hd hro hv hv' :=
    PoolEqAtR.proof_duplicate hE hI hW1 hnb hL r (CEffReg.roReg hd.2 (𝓔.has_fx.2 hro)) hv hv'
  commuteRo r hd₁ hro₁ hd₂ hro₂ hv hv' :=
    PoolEqAtR.proof_commuteRo hE hI hW1 hnb hL r (CEffReg.roReg hd₁.2 (𝓔.has_fx.2 hro₁))
      (CEffReg.roReg hd₂.2 (𝓔.has_fx.2 hro₂)) hv hv'

theorem proof_hIn_ofPoolR {Ax : CAx T}
    (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg}
      {P : CAssn T Γ}, Ax L s s' P → CValidReg L s P → CValidReg L s' P → PoolEqAtR s s' P)
    {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg} {P : CAssn T Γ}
    (hl : CLaw 𝓔 Ax (fun j => j.Valid (EffSem.std hE hI hW1 hL)) false L s s' P)
    (hv : CValidReg L s P) (hv' : CValidReg L s' P) : PoolEqAtR s s' P := by
  have hRo := proof_poolRoLawsR hE hI hW1 hnb hL (𝓔 := 𝓔)
  cases hl with
  | ax h => exact hAx h hv hv'
  | observe e r h1 h2 => exact proof_poolEqAtR_observe hE hI hW1 hnb hL e r h1 h2 hv hv'
  | observeDiscard Q _ => exact proof_poolEqAtR_observeDiscard hE hI hW1 hnb hL Q _ hv hv'
  | discard r h1 h2 => exact hRo.discard _ h1 h2 hv hv'
  | duplicate r h1 h2 => exact hRo.duplicate r h1 h2 hv hv'
  | commuteRo r h1 h2 h3 h4 => exact hRo.commuteRo r h1 h2 h3 h4 hv hv'

end Laws

end Ref

end SSA.Designated
