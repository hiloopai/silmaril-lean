module

public import Silmaril.SSA.Krishnaswami.Ord.RegRen.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ord/RegRen.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

variable {S : Sig}

theorem Ren.proof_appLift_comp {K K' K'' : Ctx S} (ρ : Ren K K') (ρ' : Ren K' K'') : (N : Ctx S) →
    Ren.appLift N (ρ.comp ρ') = (Ren.appLift N ρ).comp (Ren.appLift N ρ')
  | [] => rfl
  | _ :: N => by
      show (Ren.appLift N (ρ.comp ρ')).lift = _
      rw [Ren.proof_appLift_comp ρ ρ' N, Ren.lift_comp]
      rfl

namespace Rgn

variable {Γ Δ Θ : Ctx S} {K K' K'' L : Ctx S}

@[local simp]
theorem proof_ren_id (r : Rgn S Γ L) : r.ren (Ren.id Γ) = r := by
  induction r with
  | br x a => simp [ren]
  | let_ a r ih => simp [ren, ih]
  | letpair e r ih => simp [ren, ih]
  | case e r s ihr ihs => simp [ren, ihr, ihs]
  | wh N r W ihr ihW => simp [ren, ihr, ihW]

theorem proof_ren_ren (r : Rgn S Γ L) (ρ : Ren Γ Δ) (ρ' : Ren Δ Θ) :
    (r.ren ρ).ren ρ' = r.ren (ρ.comp ρ') := by
  induction r generalizing Δ Θ with
  | br x a => simp [ren, Tm.ren_ren]
  | let_ a r ih => simp [ren, Tm.ren_ren, ih, Ren.lift_comp]
  | letpair e r ih => simp [ren, Tm.ren_ren, ih, Ren.lift_comp]
  | case e r s ihr ihs => simp [ren, Tm.ren_ren, ihr, ihs, Ren.lift_comp]
  | wh N r W ihr ihW => simp [ren, ihr, ihW, Ren.lift_comp]

theorem proof_lren_lren (r : Rgn S Γ K) (κ : Ren K K') (κ' : Ren K' K'') :
    (r.lren κ).lren κ' = r.lren (κ.comp κ') := by
  induction r generalizing K' K'' with
  | br x a => simp [lren, Ren.comp]
  | let_ a r ih => simp [lren, ih]
  | letpair e r ih => simp [lren, ih]
  | case e r s ihr ihs => simp [lren, ihr, ihs]
  | wh N r W ihr ihW => simp [lren, ihr, ihW, Ren.proof_appLift_comp]

theorem proof_ren_lren (r : Rgn S Γ K) (κ : Ren K K') (ρ : Ren Γ Δ) :
    (r.lren κ).ren ρ = (r.ren ρ).lren κ := by
  induction r generalizing Δ K' with
  | br x a => simp [lren, ren]
  | let_ a r ih => simp [lren, ren, ih]
  | letpair e r ih => simp [lren, ren, ih]
  | case e r s ihr ihs => simp [lren, ren, ihr, ihs]
  | wh N r W ihr ihW => simp [lren, ren, ihr, ihW]

theorem proof_abort_ren (a : Tm S .pure Γ .zero) (ρ : Ren Γ Δ) :
    (abort (L := L) a).ren ρ = abort (a.ren ρ) := by
  simp [abort, ren, Tm.ren, Ren.lift]

theorem proof_abort_lren (a : Tm S .pure Γ .zero) (κ : Ren K K') :
    (abort a).lren κ = abort a := by
  simp only [abort, lren]
  congr 1
  funext A x
  cases x with
  | z => rfl
  | s x => cases x

end Rgn

namespace Lets

variable {L K : Ctx S}

theorem proof_wkBlocks_apply {N : Ctx S} : {Γ Δ : Ctx S} → (e : Lets S Γ Δ) → (W : Blocks S Γ L N) →
    {A : S.Ty} → (x : Var N A) → e.wkBlocks W x = (W x).ren e.wkRen.lift
  | _, _, .nil, W, _, x => by simp [wkBlocks, wkRen, Rgn.proof_ren_id]
  | _, _, .let_ a e, W, _, x => by
      simp only [wkBlocks, wkRen, proof_wkBlocks_apply e, Rgn.proof_ren_ren, Ren.lift_comp]
  | _, _, .letpair a e, W, _, x => by
      simp only [wkBlocks, wkRen, proof_wkBlocks_apply e, Rgn.proof_ren_ren, Ren.lift_comp]

end Lets

namespace Ord

theorem proof_extLift_id : (Δ : Ctx S) → {Γ : Ctx S} → extLift Δ (Ren.id Γ) = Ren.id (ext Γ Δ)
  | [], _ => rfl
  | _ :: Δ, _ => by
      show extLift Δ (Ren.id _).lift = _
      rw [Ren.lift_id]
      exact proof_extLift_id Δ

theorem proof_extLift_comp : (Δ : Ctx S) → {Γ Γ' Γ'' : Ctx S} → (ρ : Ren Γ Γ') → (ρ' : Ren Γ' Γ'') →
    extLift Δ (ρ.comp ρ') = (extLift Δ ρ).comp (extLift Δ ρ')
  | [], _, _, _, _, _ => rfl
  | _ :: Δ, _, _, _, ρ, ρ' => by
      show extLift Δ (ρ.comp ρ').lift = _
      rw [Ren.lift_comp]
      exact proof_extLift_comp Δ _ _

theorem Val.proof_ren_ren {Γ Δ Θ : Ctx S} {A : S.Ty} (ρ : Ren Γ Δ) (ρ' : Ren Δ Θ) :
    (v : Val S Γ A) → (v.ren ρ).ren ρ' = v.ren (ρ.comp ρ')
  | .var _ => rfl
  | .unit => rfl
  | .pair v w => by simp [Val.ren, Val.proof_ren_ren ρ ρ' v, Val.proof_ren_ren ρ ρ' w]
  | .inl v => by simp [Val.ren, Val.proof_ren_ren ρ ρ' v]
  | .inr v => by simp [Val.ren, Val.proof_ren_ren ρ ρ' v]

theorem Val.proof_tm_ren_ren {Γ Δ Θ : Ctx S} {A : S.Ty} (ρ : Ren Γ Δ) (ρ' : Ren Δ Θ) (v : Val S Γ A) :
    (v.ren ρ).tm.ren ρ' = (v.ren (ρ.comp ρ')).tm := by
  rw [← Val.tm_ren, Val.proof_ren_ren]

theorem Tmr.proof_rgn_ren_ren {J K : Ctx S} (κ : Ren J K) : {Γ Δ Θ : Ctx S} → (τ : Tmr S Γ J) →
    (ρ : Ren Γ Δ) → (θ : Ren Δ Θ) → (τ.ren κ ρ).rgn.ren θ = (τ.ren κ (ρ.comp θ)).rgn
  | _, _, _, .br ℓ v, ρ, θ => by simp only [Tmr.ren, Tmr.rgn, Rgn.ren, Val.proof_tm_ren_ren]
  | _, _, _, .case v τ₁ τ₂, ρ, θ => by
      simp only [Tmr.ren, Tmr.rgn, Rgn.ren, Val.proof_tm_ren_ren, Tmr.proof_rgn_ren_ren κ τ₁,
        Tmr.proof_rgn_ren_ren κ τ₂, Ren.lift_comp]
  | _, _, _, .abort v, ρ, θ => by
      simp only [Tmr.ren, Tmr.rgn, Rgn.proof_abort_ren, Val.proof_tm_ren_ren]

theorem Tmr.proof_rgn_ren_lren {J K K' : Ctx S} (κ : Ren J K) (μ : Ren K K') : {Γ Δ : Ctx S} →
    (τ : Tmr S Γ J) → (ρ : Ren Γ Δ) → (τ.ren κ ρ).rgn.lren μ = (τ.ren (κ.comp μ) ρ).rgn
  | _, _, .br ℓ v, ρ => rfl
  | _, _, .case v τ₁ τ₂, ρ => by
      simp only [Tmr.ren, Tmr.rgn, Rgn.lren, Tmr.proof_rgn_ren_lren κ μ τ₁, Tmr.proof_rgn_ren_lren κ μ τ₂]
  | _, _, .abort v, ρ => by simp only [Tmr.ren, Tmr.rgn, Rgn.proof_abort_lren]

theorem Blk.proof_tmr_ren {J K : Ctx S} (κ : Ren J K) : {Γ Γ' Δ : Ctx S} → (ρ : Ren Γ Γ') →
    (β : Blk S Γ Δ J) → (β.ren κ ρ).tmr = β.tmr.ren κ (extLift Δ ρ)
  | _, _, _, _, .end_ _ => rfl
  | _, _, _, ρ, .let_ _ β => Blk.proof_tmr_ren κ ρ.lift β
  | _, _, _, ρ, .pop _ _ β => Blk.proof_tmr_ren κ ρ.lift β
  | _, _, _, ρ, .eop _ _ β => Blk.proof_tmr_ren κ ρ.lift β
  | _, _, _, ρ, .letpair _ β => Blk.proof_tmr_ren κ ρ.lift.lift β

theorem Blk.proof_lets_ren_lab {J K K' : Ctx S} (κ : Ren J K) (κ' : Ren J K') : {Γ Γ' Δ : Ctx S} →
    (ρ : Ren Γ Γ') → (β : Blk S Γ Δ J) → (β.ren κ ρ).lets = (β.ren κ' ρ).lets
  | _, _, _, _, .end_ _ => rfl
  | _, _, _, ρ, .let_ _ β => by simp only [Blk.ren, Blk.lets, Blk.proof_lets_ren_lab κ κ' ρ.lift β]
  | _, _, _, ρ, .pop _ _ β => by simp only [Blk.ren, Blk.lets, Blk.proof_lets_ren_lab κ κ' ρ.lift β]
  | _, _, _, ρ, .eop _ _ β => by simp only [Blk.ren, Blk.lets, Blk.proof_lets_ren_lab κ κ' ρ.lift β]
  | _, _, _, ρ, .letpair _ β => by
      simp only [Blk.ren, Blk.lets, Blk.proof_lets_ren_lab κ κ' ρ.lift.lift β]

theorem Blk.proof_plug_ren {J K L : Ctx S} (κ : Ren J K) : {Γ Γ' Γ'' Δ : Ctx S} → (ρ : Ren Γ Γ') →
    (θ : Ren Γ' Γ'') → (β : Blk S Γ Δ J) → (q : Rgn S (ext Γ' Δ) L) →
    ((β.ren κ ρ).lets.plug q).ren θ = (β.ren κ (ρ.comp θ)).lets.plug (q.ren (extLift Δ θ))
  | _, _, _, _, _, _, .end_ _, _ => rfl
  | _, _, _, _, ρ, θ, .let_ v β, q => by
      simp only [Blk.ren, Blk.lets, Lets.plug, Rgn.ren, Val.proof_tm_ren_ren, Ren.lift_comp]
      exact congrArg _ (Blk.proof_plug_ren κ ρ.lift θ.lift β q)
  | _, _, _, _, ρ, θ, .pop p v β, q => by
      simp only [Blk.ren, Blk.lets, Lets.plug, Rgn.ren, Tm.ren, Val.proof_tm_ren_ren, Ren.lift_comp]
      exact congrArg _ (Blk.proof_plug_ren κ ρ.lift θ.lift β q)
  | _, _, _, _, ρ, θ, .eop f v β, q => by
      simp only [Blk.ren, Blk.lets, Lets.plug, Rgn.ren, Tm.ren, ← Tm.up_ren, Val.proof_tm_ren_ren,
        Ren.lift_comp]
      exact congrArg _ (Blk.proof_plug_ren κ ρ.lift θ.lift β q)
  | _, _, _, _, ρ, θ, .letpair v β, q => by
      simp only [Blk.ren, Blk.lets, Lets.plug, Rgn.ren, Val.proof_tm_ren_ren, Ren.lift_comp]
      exact congrArg _ (Blk.proof_plug_ren κ ρ.lift.lift θ.lift.lift β q)

theorem Blk.proof_wkRen_lets {J : Ctx S} {A : S.Ty} : {Γ Δ : Ctx S} → (β : Blk S Γ Δ J) →
    (x : Var Γ A) → β.lets.wkRen x = Var.extL x
  | _, _, .end_ _, _ => rfl
  | _, _, .let_ _ β, x => Blk.proof_wkRen_lets β (.s x)
  | _, _, .pop _ _ β, x => Blk.proof_wkRen_lets β (.s x)
  | _, _, .eop _ _ β, x => Blk.proof_wkRen_lets β (.s x)
  | _, _, .letpair _ β, x => Blk.proof_wkRen_lets β (.s (.s x))

theorem Blk.proof_tmr_rgn_lren {J K K' Γ Γ' Δ : Ctx S} (κ : Ren J K) (μ : Ren K K') (ρ : Ren Γ Γ')
    (β : Blk S Γ Δ J) : (β.ren κ ρ).tmr.rgn.lren μ = (β.ren (κ.comp μ) ρ).tmr.rgn := by
  rw [Blk.proof_tmr_ren, Tmr.proof_rgn_ren_lren, ← Blk.proof_tmr_ren]

variable {Γ' Γ Δ J K : Ctx S}

theorem proof_lvl_perm (B : Blk S Γ' Δ J) (ρ : Ren Γ' Γ) {C C' : Ctx S} (π : Ren C C') (π' : Ren C' C)
    (hπ : ∀ ⦃A : S.Ty⦄ (x : Var C' A), π (π' x) = x) (κ : Ren J (C ++ K)) (κ' : Ren J (C' ++ K))
    (hκ : κ = κ'.comp (Ren.appMap K π'))
    (W : ∀ ⦃A : S.Ty⦄, Var C A → Rgn S (A :: ext Γ Δ) (C ++ K))
    (W' : ∀ ⦃A : S.Ty⦄, Var C' A → Rgn S (A :: ext Γ Δ) (C' ++ K))
    (hW : ∀ ⦃A : S.Ty⦄ (x : Var C A), Rgn.Eqv (W x) ((W' (π x)).lren (Ren.appMap K π'))) :
    Rgn.Eqv (lvl B ρ C κ W) (lvl B ρ C' κ' W') := by
  subst hκ
  simp only [lvl]
  rw [Blk.proof_lets_ren_lab (κ'.comp (Ren.appMap K π')) κ', ← Blk.proof_tmr_rgn_lren]
  exact Lets.plug_congr _
    ((Rgn.Eqv.wh_congr (Rgn.Eqv.refl _) hW).trans (Rgn.wh_perm π π' hπ _ W'))

theorem proof_lvl_hoist {Γa' Δa J_a Γb' Δb J_b M C R : Ctx S} {B : S.Ty}
    (B_a : Blk S Γa' Δa J_a) (ρ_a : Ren Γa' Γ) (κ_a : Ren J_a ((B :: R) ++ K))
    (B_b : Blk S Γb' Δb J_b) (ρ_b : Ren Γb' (B :: ext Γ Δa))
    (κ_b : Ren J_b (M ++ (C ++ ((B :: R) ++ K))))
    (W_R : ∀ ⦃A : S.Ty⦄, Var R A → Rgn S (A :: ext Γ Δa) ((B :: R) ++ K))
    (W_C : ∀ ⦃A : S.Ty⦄, Var C A → Rgn S (A :: ext Γ Δa) (C ++ ((B :: R) ++ K)))
    (W_M : ∀ ⦃A : S.Ty⦄, Var M A →
      Rgn S (A :: ext (B :: ext Γ Δa) Δb) (M ++ (C ++ ((B :: R) ++ K)))) :
    Rgn.Eqv
      (lvl B_a ρ_a (B :: R) κ_a (Rgn.consBlocks
        (lvl B_b ρ_b (M ++ C) (κ_b.comp (Ren.assocInv M))
          (Rgn.catBlocks (fun _ c => ((W_C c).ren (wkExt B Δb).lift).lren (Ren.appR M)) W_M))
        W_R))
      (lvl B_a ρ_a (C ++ (B :: R)) ((κ_a.comp (Ren.appR C)).comp (Ren.assocInv C))
        (Rgn.catBlocks
          (Rgn.consBlocks (lvl B_b ρ_b M κ_b W_M) fun _ r => (W_R r).lren (Ren.appR C))
          W_C)) := by
  have h := Rgn.hoist (B_b.ren κ_b ρ_b).lets (B_a.ren κ_a ρ_a).tmr.rgn W_R W_C
    (B_b.ren κ_b ρ_b).tmr.rgn W_M
  have hwk : (Ren.wk.comp (B_b.ren κ_b ρ_b).lets.wkRen : Ren (ext Γ Δa) _) = wkExt B Δb := by
    funext A x
    exact Blk.proof_wkRen_lets _ _
  simp only [Lets.proof_wkBlocks_apply, Rgn.proof_ren_ren, ← Ren.lift_comp, hwk] at h
  simp only [lvl]
  rw [Blk.proof_lets_ren_lab ((κ_a.comp (Ren.appR C)).comp (Ren.assocInv C)) κ_a,
    Blk.proof_lets_ren_lab (κ_b.comp (Ren.assocInv M)) κ_b, ← Blk.proof_tmr_rgn_lren, ← Blk.proof_tmr_rgn_lren,
    ← Blk.proof_tmr_rgn_lren]
  exact Lets.plug_congr _ h

end Ord

end SSA
