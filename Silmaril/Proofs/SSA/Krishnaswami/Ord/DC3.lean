module

public import Silmaril.SSA.Krishnaswami.Ord.DC3.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ord/DC3.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA.Ord

open Flow

variable {S : Sig}

theorem Val.proof_ren_id_eq {Γ : Ctx S} {A : S.Ty} : (v : Val S Γ A) → v.ren (Ren.id Γ) = v
  | .var _ => rfl
  | .unit => rfl
  | .pair v w => by simp only [Val.ren, Val.proof_ren_id_eq v, Val.proof_ren_id_eq w]
  | .inl v => by simp only [Val.ren, Val.proof_ren_id_eq v]
  | .inr v => by simp only [Val.ren, Val.proof_ren_id_eq v]

theorem Tmr.proof_ren_id_eq {J : Ctx S} : {Γ : Ctx S} → (τ : Tmr S Γ J) →
    τ.ren (Ren.id J) (Ren.id Γ) = τ
  | _, .br _ v => by simp only [Tmr.ren, Val.proof_ren_id_eq]; rfl
  | _, .case v τ₁ τ₂ => by
      simp only [Tmr.ren, Val.proof_ren_id_eq, Ren.lift_id, Tmr.proof_ren_id_eq τ₁, Tmr.proof_ren_id_eq τ₂]
  | _, .abort v => by simp only [Tmr.ren, Val.proof_ren_id_eq]

theorem Blk.proof_ren_id_eq {J : Ctx S} : {Γ Δ : Ctx S} → (β : Blk S Γ Δ J) →
    β.ren (Ren.id J) (Ren.id Γ) = β
  | _, _, .end_ τ => by simp only [Blk.ren, Tmr.proof_ren_id_eq]
  | _, _, .let_ v β => by simp only [Blk.ren, Val.proof_ren_id_eq, Ren.lift_id, Blk.proof_ren_id_eq β]
  | _, _, .pop p v β => by simp only [Blk.ren, Val.proof_ren_id_eq, Ren.lift_id, Blk.proof_ren_id_eq β]
  | _, _, .eop f v β => by simp only [Blk.ren, Val.proof_ren_id_eq, Ren.lift_id, Blk.proof_ren_id_eq β]
  | _, _, .letpair v β => by simp only [Blk.ren, Val.proof_ren_id_eq, Ren.lift_id, Blk.proof_ren_id_eq β]

theorem Tmr.proof_rgn_ren_id {J Γ Δ : Ctx S} (τ : Tmr S Γ J) (ρ : Ren Γ Δ) :
    (τ.ren (Ren.id J) ρ).rgn = τ.rgn.ren ρ := by
  have h := Tmr.rgn_ren_ren (Ren.id J) τ (Ren.id Γ) ρ
  rw [Tmr.proof_ren_id_eq] at h
  exact h.symm

section ExtThin

variable {Γ Γ' Δ Δ' : Ctx S}

theorem proof_extThin_extL (θ : Ren Δ' Δ) (σ : Ren Γ' Γ) {A : S.Ty} (x : Var Γ' A) :
    extThin θ σ (Var.extL (Δ := Δ') x) = Var.extL (σ x) := by
  simp only [extThin, Var.extSplit_extL]

theorem proof_extThin_extR (θ : Ren Δ' Δ) (σ : Ren Γ' Γ) {A : S.Ty} (y : Var Δ' A) :
    extThin θ σ (Var.extR (Γ := Γ') y) = Var.extR (θ y) := by
  simp only [extThin, Var.extSplit_extR]

theorem proof_extThin_lift {A : S.Ty} (θ : Ren Δ' Δ) (σ : Ren Γ' Γ) :
    extThin (Δ' := A :: Δ') (Δ := A :: Δ) θ.lift σ = extThin θ (σ.lift (A := A)) := by
  funext B x
  rcases Var.ext_cases Δ' (Γ := A :: Γ') x with ⟨w, rfl⟩ | ⟨y, rfl⟩
  · cases w with
    | z =>
      refine (proof_extThin_extR (Δ' := A :: Δ') (Δ := A :: Δ) θ.lift σ .z).trans ?_
      exact (proof_extThin_extL (Γ := A :: Γ) θ (σ.lift (A := A)) .z).symm
    | s w =>
      refine (proof_extThin_extL (Δ' := A :: Δ') (Δ := A :: Δ) θ.lift σ w).trans ?_
      exact (proof_extThin_extL (Γ := A :: Γ) θ (σ.lift (A := A)) (.s w)).symm
  · refine (proof_extThin_extR (Δ' := A :: Δ') (Δ := A :: Δ) θ.lift σ (.s y)).trans ?_
    exact (proof_extThin_extR (Γ := A :: Γ) θ (σ.lift (A := A)) y).symm

theorem proof_extThin_wk {A : S.Ty} (θ : Ren Δ' Δ) (σ : Ren Γ' Γ) :
    extThin (Δ := A :: Δ) (θ.comp Ren.wk) σ = extThin θ (σ.comp (Ren.wk (A := A))) := by
  funext B x
  rcases Var.ext_cases Δ' x with ⟨w, rfl⟩ | ⟨y, rfl⟩
  · refine (proof_extThin_extL (Δ := A :: Δ) (θ.comp Ren.wk) σ w).trans ?_
    exact (proof_extThin_extL θ (σ.comp Ren.wk) w).symm
  · refine (proof_extThin_extR (Δ := A :: Δ) (θ.comp Ren.wk) σ y).trans ?_
    exact (proof_extThin_extR θ (σ.comp Ren.wk) y).symm

end ExtThin

namespace Blk.Dead

variable {J : Ctx S}

theorem proof_refl : {Γ Δ : Ctx S} → (β : Blk S Γ Δ J) → Blk.Dead (Ren.id Γ) (Ren.id Δ) β β
  | _, _, .end_ τ => by
      have h := Blk.Dead.end_ (Ren.id _) (Ren.id _) τ
      rwa [Tmr.proof_ren_id_eq] at h
  | _, _, .let_ v β => by
      have h := Blk.Dead.let_ (σ := Ren.id _) (θ := Ren.id _) v
        (by rw [Ren.lift_id]; exact proof_refl β)
      rwa [Val.proof_ren_id_eq, Ren.lift_id] at h
  | _, _, .pop p v β => by
      have h := Blk.Dead.pop (σ := Ren.id _) (θ := Ren.id _) p v
        (by rw [Ren.lift_id]; exact proof_refl β)
      rwa [Val.proof_ren_id_eq, Ren.lift_id] at h
  | _, _, .eop f v β => by
      have h := Blk.Dead.eop (σ := Ren.id _) (θ := Ren.id _) f v
        (by rw [Ren.lift_id]; exact proof_refl β)
      rwa [Val.proof_ren_id_eq, Ren.lift_id] at h
  | _, _, .letpair v β => by
      have h := Blk.Dead.letpair (σ := Ren.id _) (θ := Ren.id _) v
        (by rw [Ren.lift_id, Ren.lift_id]; exact proof_refl β)
      rwa [Val.proof_ren_id_eq, Ren.lift_id, Ren.lift_id] at h

variable {Γ Γ' Δ Δ' : Ctx S} {σ : Ren Γ' Γ} {θ : Ren Δ' Δ} {β : Blk S Γ Δ J} {β' : Blk S Γ' Δ' J}

theorem proof_inj (h : Blk.Dead σ θ β β') : ∀ ⦃A : S.Ty⦄ (y y' : Var Δ' A), θ y = θ y' → y = y' := by
  have hl : ∀ {Δ Δ' : Ctx S} {B : S.Ty} {θ : Ren Δ' Δ},
      (∀ ⦃A : S.Ty⦄ (y y' : Var Δ' A), θ y = θ y' → y = y') →
      ∀ ⦃A : S.Ty⦄ (y y' : Var (B :: Δ') A), θ.lift y = θ.lift y' → y = y' := by
    intro Δ Δ' B θ ih A y y' e
    cases y with
    | z =>
      cases y' with
      | z => rfl
      | s y' => cases e
    | s y =>
      cases y' with
      | z => cases e
      | s y' => exact congrArg Var.s (ih y y' (Var.s.inj e))
  induction h with
  | end_ σ θ τ' => intro A y; cases y
  | let_ v' _ ih => exact hl ih
  | pop p v' _ ih => exact hl ih
  | eop f v' _ ih => exact hl ih
  | letpair v' _ ih => exact hl (hl ih)
  | drop_let v _ ih => exact fun A y y' e => ih y y' (Var.s.inj e)
  | drop_pop p v _ ih => exact fun A y y' e => ih y y' (Var.s.inj e)
  | drop_letpair v _ ih => exact fun A y y' e => ih y y' (Var.s.inj (Var.s.inj e))

theorem proof_tmr (h : Blk.Dead σ θ β β') : β.tmr = β'.tmr.ren (Ren.id J) (extThin θ σ) := by
  induction h with
  | end_ σ θ τ' => rfl
  | let_ v' _ ih => rw [proof_extThin_lift]; exact ih
  | pop p v' _ ih => rw [proof_extThin_lift]; exact ih
  | eop f v' _ ih => rw [proof_extThin_lift]; exact ih
  | letpair v' _ ih => rw [proof_extThin_lift, proof_extThin_lift]; exact ih
  | drop_let v _ ih => rw [proof_extThin_wk]; exact ih
  | drop_pop p v _ ih => rw [proof_extThin_wk]; exact ih
  | @drop_letpair Γ Γ' Δ Δ' A B σ θ v β β' _ ih =>
      have e : extThin (Δ := A :: B :: Δ) (θ.comp (Ren.wk.comp Ren.wk)) σ =
          extThin θ (σ.comp (Ren.wk.comp Ren.wk)) :=
        (proof_extThin_wk (θ.comp Ren.wk) σ).trans (proof_extThin_wk θ (σ.comp Ren.wk))
      rw [e]
      exact ih

theorem proof_ren {K : Ctx S} (κ : Ren J K) (h : Blk.Dead σ θ β β') :
    ∀ {Γ₁ Γ₁' : Ctx S} (ρ : Ren Γ Γ₁) (ρ' : Ren Γ' Γ₁') (ρs : Ren Γ₁' Γ₁),
      σ.comp ρ = ρ'.comp ρs → Blk.Dead ρs θ (β.ren κ ρ) (β'.ren κ ρ') := by
  induction h with
  | end_ σ θ τ' =>
    intro Γ₁ Γ₁' ρ ρ' ρs hσ
    have e : (τ'.ren (Ren.id J) σ).ren κ ρ = (τ'.ren κ ρ').ren (Ren.id K) ρs := by
      rw [Tmr.ren_comp, Tmr.ren_comp, hσ]
      rfl
    show Blk.Dead ρs θ (.end_ ((τ'.ren (Ren.id J) σ).ren κ ρ)) (.end_ (τ'.ren κ ρ'))
    rw [e]
    exact .end_ ρs θ _
  | @let_ Γ Γ' Δ Δ' A σ θ v' β β' _ ih =>
    intro Γ₁ Γ₁' ρ ρ' ρs hσ
    have e : (v'.ren σ).ren ρ = (v'.ren ρ').ren ρs := by rw [Val.ren_ren, Val.ren_ren, hσ]
    show Blk.Dead ρs θ.lift (.let_ ((v'.ren σ).ren ρ) (β.ren κ ρ.lift))
      (.let_ (v'.ren ρ') (β'.ren κ ρ'.lift))
    rw [e]
    exact .let_ _ (ih ρ.lift ρ'.lift ρs.lift (by rw [← Ren.lift_comp, hσ, Ren.lift_comp]))
  | @pop Γ Γ' Δ Δ' σ θ p v' β β' _ ih =>
    intro Γ₁ Γ₁' ρ ρ' ρs hσ
    have e : (v'.ren σ).ren ρ = (v'.ren ρ').ren ρs := by rw [Val.ren_ren, Val.ren_ren, hσ]
    show Blk.Dead ρs θ.lift (.pop p ((v'.ren σ).ren ρ) (β.ren κ ρ.lift))
      (.pop p (v'.ren ρ') (β'.ren κ ρ'.lift))
    rw [e]
    exact .pop p _ (ih ρ.lift ρ'.lift ρs.lift (by rw [← Ren.lift_comp, hσ, Ren.lift_comp]))
  | @eop Γ Γ' Δ Δ' σ θ f v' β β' _ ih =>
    intro Γ₁ Γ₁' ρ ρ' ρs hσ
    have e : (v'.ren σ).ren ρ = (v'.ren ρ').ren ρs := by rw [Val.ren_ren, Val.ren_ren, hσ]
    show Blk.Dead ρs θ.lift (.eop f ((v'.ren σ).ren ρ) (β.ren κ ρ.lift))
      (.eop f (v'.ren ρ') (β'.ren κ ρ'.lift))
    rw [e]
    exact .eop f _ (ih ρ.lift ρ'.lift ρs.lift (by rw [← Ren.lift_comp, hσ, Ren.lift_comp]))
  | @letpair Γ Γ' Δ Δ' A B σ θ v' β β' _ ih =>
    intro Γ₁ Γ₁' ρ ρ' ρs hσ
    have e : (v'.ren σ).ren ρ = (v'.ren ρ').ren ρs := by rw [Val.ren_ren, Val.ren_ren, hσ]
    show Blk.Dead ρs θ.lift.lift (.letpair ((v'.ren σ).ren ρ) (β.ren κ ρ.lift.lift))
      (.letpair (v'.ren ρ') (β'.ren κ ρ'.lift.lift))
    rw [e]
    exact .letpair _ (ih ρ.lift.lift ρ'.lift.lift ρs.lift.lift
      (by rw [← Ren.lift_comp, ← Ren.lift_comp, hσ, Ren.lift_comp, Ren.lift_comp]))
  | @drop_let Γ Γ' Δ Δ' A σ θ v β β' _ ih =>
    intro Γ₁ Γ₁' ρ ρ' ρs hσ
    refine .drop_let _ (ih ρ.lift ρ' (ρs.comp Ren.wk) ?_)
    funext C x
    exact congrArg Var.s (congrArg (fun r : Ren Γ' Γ₁ => r x) hσ)
  | @drop_pop Γ Γ' Δ Δ' σ θ p v β β' _ ih =>
    intro Γ₁ Γ₁' ρ ρ' ρs hσ
    refine .drop_pop p _ (ih ρ.lift ρ' (ρs.comp Ren.wk) ?_)
    funext C x
    exact congrArg Var.s (congrArg (fun r : Ren Γ' Γ₁ => r x) hσ)
  | @drop_letpair Γ Γ' Δ Δ' A B σ θ v β β' _ ih =>
    intro Γ₁ Γ₁' ρ ρ' ρs hσ
    refine .drop_letpair _ (ih ρ.lift.lift ρ' (ρs.comp (Ren.wk.comp Ren.wk)) ?_)
    funext C x
    exact congrArg (fun y => Var.s (Var.s y)) (congrArg (fun r : Ren Γ' Γ₁ => r x) hσ)

theorem proof_plug_eqv {K : Ctx S} (h : Blk.Dead σ θ β β') :
    ∀ {q : Rgn S (ext Γ Δ) K} {q' : Rgn S (ext Γ' Δ') K}, Rgn.Eqv q (q'.ren (extThin θ σ)) →
      Rgn.Eqv (β.lets.plug q) ((β'.lets.plug q').ren σ) := by
  induction h with
  | end_ σ θ τ' =>
    intro q q' hq
    exact hq
  | @let_ Γ Γ' Δ Δ' A σ θ v' β β' _ ih =>
    intro q q' hq
    rw [proof_extThin_lift] at hq
    simp only [Blk.lets, Lets.plug, Rgn.ren, Val.tm_ren]
    exact Rgn.Eqv.let_congr _ (ih hq)
  | @pop Γ Γ' Δ Δ' σ θ p v' β β' _ ih =>
    intro q q' hq
    rw [proof_extThin_lift] at hq
    simp only [Blk.lets, Lets.plug, Rgn.ren, Tm.ren, Val.tm_ren]
    exact Rgn.Eqv.let_congr _ (ih hq)
  | @eop Γ Γ' Δ Δ' σ θ f v' β β' _ ih =>
    intro q q' hq
    rw [proof_extThin_lift] at hq
    simp only [Blk.lets, Lets.plug, Rgn.ren, Tm.ren, ← Tm.up_ren, Val.tm_ren]
    exact Rgn.Eqv.let_congr _ (ih hq)
  | @letpair Γ Γ' Δ Δ' A B σ θ v' β β' _ ih =>
    intro q q' hq
    rw [proof_extThin_lift, proof_extThin_lift] at hq
    simp only [Blk.lets, Lets.plug, Rgn.ren, Val.tm_ren]
    exact Rgn.Eqv.letpair_congr _ (ih hq)
  | @drop_let Γ Γ' Δ Δ' A σ θ v β β' _ ih =>
    intro q q' hq
    rw [proof_extThin_wk] at hq
    have h := ih hq
    rw [← Rgn.ren_ren] at h
    exact (Rgn.Eqv.let_congr v.tm h).trans (Rgn.let_dead v.tm _)
  | @drop_pop Γ Γ' Δ Δ' σ θ p v β β' _ ih =>
    intro q q' hq
    rw [proof_extThin_wk] at hq
    have h := ih hq
    rw [← Rgn.ren_ren] at h
    exact (Rgn.Eqv.let_congr (Tm.pop p v.tm) h).trans (Rgn.let_dead (Tm.pop p v.tm) _)
  | @drop_letpair Γ Γ' Δ Δ' A B σ θ v β β' _ ih =>
    intro q q' hq
    have e : extThin (Δ := A :: B :: Δ) (θ.comp (Ren.wk.comp Ren.wk)) σ =
        extThin θ (σ.comp (Ren.wk.comp Ren.wk)) :=
      (proof_extThin_wk (θ.comp Ren.wk) σ).trans (proof_extThin_wk θ (σ.comp Ren.wk))
    rw [e] at hq
    have h := ih hq
    rw [← Rgn.ren_ren] at h
    exact (Rgn.Eqv.letpair_congr v.tm h).trans (Rgn.letpair_dead v.tm _)

theorem proof_head_letpair {Γ Δ : Ctx S} {A B : S.Ty} (v : Val S Γ (.prod A B)) (β' : Blk S Γ Δ J) :
    Blk.Dead (Ren.id Γ) ((Ren.id Δ).comp (Ren.wk.comp Ren.wk))
      (.letpair v (β'.ren (Ren.id J) (Ren.wk.comp Ren.wk))) β' := by
  have h := (proof_refl β').proof_ren (Ren.id J) ((Ren.wk (A := A)).comp (Ren.wk (A := B))) (Ren.id Γ)
    (Ren.wk.comp Ren.wk) rfl
  rw [Blk.proof_ren_id_eq] at h
  exact .drop_letpair v h

end Blk.Dead

section Names

variable {Γ N : Ctx S} {bnd bnd' : Option (Lab N) → Ctx S}

theorem GVar.proof_map_inj {θ : ∀ n, Ren (bnd' n) (bnd n)}
    (hθ : ∀ n ⦃A : S.Ty⦄ (y y' : Var (bnd' n) A), θ n y = θ n y' → y = y') {A : S.Ty}
    {g g' : GVar Γ N bnd' A} (h : g.map θ = g'.map θ) : g = g' := by
  cases g with
  | inp x =>
    cases g' with
    | inp x' => cases h; rfl
    | param x' => cases h
    | bnd n' y' => cases h
  | param x =>
    cases g' with
    | inp x' => cases h
    | param x' => cases h; rfl
    | bnd n' y' => cases h
  | bnd n y =>
    cases g' with
    | inp x' => cases h
    | param x' => cases h
    | bnd n' y' =>
      have hn : n = n' := by injection h
      subst hn
      have hy : θ n y = θ n y' := by injection h
      rw [hθ n y y' hy]

end Names

namespace Iface

variable {Γ L : Ctx S}

variable {P : Iface S Γ L} {bnd' : P.Node → Ctx S}
  {useName' : ∀ (n : P.Node) ⦃A : S.Ty⦄, Var (P.use n) A → GVar Γ P.N bnd' A}
  {θ : ∀ n, Ren (bnd' n) (P.bnd n)}

theorem proof_entName_thin (n : P.Node) ⦃A : S.Ty⦄ (e : Var (ent n) A) :
    P.entName n e = GVar.map θ ((P.thin bnd' useName').entName n e) := by
  rcases n with _ | ⟨B, ℓ⟩
  · cases e
  · cases e with
    | z => rfl
    | s e => cases e

variable {Γs Γs' : Ctx S} {νΓ : ∀ ⦃A : S.Ty⦄, Var Γs A → P.VarName A}
  {νΓ' : ∀ ⦃A : S.Ty⦄, Var Γs' A → GVar Γ P.N bnd' A} {ρs : Ren Γs' Γs}

theorem proof_scopeName_thin (n : P.Node)
    (ha : ∀ ⦃A : S.Ty⦄ (y : Var Γs' A), νΓ (ρs y) = (νΓ' y).map θ) ⦃A : S.Ty⦄
    (x : Var (ext (ent n ++ Γs') (bnd' n)) A) :
    P.scopeName n νΓ (extThin (θ n) (Ren.appLift (ent n) ρs) x) =
      GVar.map θ ((P.thin bnd' useName').scopeName n νΓ' x) := by
  rcases Var.ext_cases (bnd' n) x with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · rw [proof_extThin_extL]
    rcases Var.app_cases (ent n) y with ⟨e, rfl⟩ | ⟨z, rfl⟩
    · rw [Ren.appLift_appL]
      exact ((scopeName_extL_appL n νΓ e).trans (proof_entName_thin n e)).trans
        (congrArg (GVar.map θ)
          (scopeName_extL_appL (P := P.thin bnd' useName') n νΓ' e).symm)
    · rw [Ren.appLift_appR]
      exact ((scopeName_extL_appR n νΓ (ρs z)).trans (ha z)).trans
        (congrArg (GVar.map θ)
          (scopeName_extL_appR (P := P.thin bnd' useName') n νΓ' z).symm)
  · rw [proof_extThin_extR]
    exact (scopeName_extR n νΓ (θ n y)).trans
      (congrArg (GVar.map θ) (scopeName_extR (P := P.thin bnd' useName') n νΓ' y).symm)

theorem proof_scopeName_thin_surj (n : P.Node)
    (hb : ∀ ⦃A : S.Ty⦄ (y : Var Γs A) (g : GVar Γ P.N bnd' A), νΓ y = g.map θ → ∃ y', ρs y' = y)
    ⦃A : S.Ty⦄ (y : Var (ext (ent n ++ Γs) (P.bnd n)) A) (g : GVar Γ P.N bnd' A)
    (h : P.scopeName n νΓ y = g.map θ) :
    ∃ y' : Var (ext (ent n ++ Γs') (bnd' n)) A,
      extThin (θ n) (Ren.appLift (ent n) ρs) y' = y := by
  rcases Var.ext_cases (P.bnd n) y with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · rcases Var.app_cases (ent n) y with ⟨e, rfl⟩ | ⟨z, rfl⟩
    · exact ⟨Var.extL e.appL, by rw [proof_extThin_extL, Ren.appLift_appL]⟩
    · rw [scopeName_extL_appR] at h
      obtain ⟨z', rfl⟩ := hb z g h
      exact ⟨Var.extL (Var.appR (ent n) z'), by rw [proof_extThin_extL, Ren.appLift_appR]⟩
  · rw [scopeName_extR] at h
    cases g with
    | inp x => cases h
    | param x => cases h
    | bnd m y' =>
      have hm : n = m := by injection h
      subst hm
      have hy : y = θ n y' := by injection h
      subst hy
      exact ⟨Var.extR y', proof_extThin_extR _ _ y'⟩

variable {keep : Lab P.N → Prop} {par : P.KLab keep → Option (P.KLab keep)}
  {G : Prog P} {G' : Prog (P.thin bnd' useName')}

theorem Der.proof_exists_thin (hname : ∀ (n : P.Node) ⦃A : S.Ty⦄ (x : Var (P.use n) A),
      (useName' n x).map θ = P.useName n x)
    (hG : ∀ n, Blk.Dead (Ren.id _) (θ n) (G.blk n) (G'.blk n))
    {Γs : Ctx S} {νΓ : ∀ ⦃A : S.Ty⦄, Var Γs A → P.VarName A} {Ks : Ctx S}
    {νK : ∀ ⦃A : S.Ty⦄, Var Ks A → P.LabName A} {n : Option (P.KLab keep)}
    (d : P.Der keep par Γs νΓ Ks νK n) :
    ∀ {Γs' : Ctx S} (νΓ' : ∀ ⦃A : S.Ty⦄, Var Γs' A → GVar Γ P.N bnd' A) (ρs : Ren Γs' Γs),
      (∀ ⦃A : S.Ty⦄ (y : Var Γs' A), νΓ (ρs y) = (νΓ' y).map θ) →
      (∀ ⦃A : S.Ty⦄ (y : Var Γs A) (g : GVar Γ P.N bnd' A), νΓ y = g.map θ → ∃ y', ρs y' = y) →
      ∃ d' : (P.thin bnd' useName').Der keep par Γs' νΓ' Ks νK n,
        Rgn.Eqv (d.reg G) ((d'.reg G').ren (Ren.appLift _ ρs)) := by
  have hθ : ∀ n ⦃A : S.Ty⦄ (y y' : Var (bnd' n) A), θ n y = θ n y' → y = y' :=
    fun n => (hG n).proof_inj
  induction d with
  | @dom Γs νΓ Ks νK n C ch hk hpar hinj hsurj ρ hρ κ hκ sub ih =>
    intro Γs' νΓ' ρs ha hb
    -- the premise `Γ' ⊆ Γ` in the new scope
    have hex : ∀ (A : S.Ty) (x : Var (P.use (n.map Subtype.val)) A), ∃ y', ρs y' = ρ x :=
      fun A x => hb (ρ x) (useName' _ x) ((hρ x).trans (hname _ x).symm)
    obtain ⟨ρ', hρ'⟩ : ∃ r : Ren (P.use (n.map Subtype.val)) Γs',
        ∀ ⦃A : S.Ty⦄ (x : Var (P.use (n.map Subtype.val)) A), ρs (r x) = ρ x := by
      choose f hf using hex
      exact ⟨fun A x => f A x, fun A x => hf A x⟩
    have hρ'n : ∀ ⦃A : S.Ty⦄ (x : Var (P.use (n.map Subtype.val)) A),
        νΓ' (ρ' x) = useName' (n.map Subtype.val) x := fun A x =>
      GVar.proof_map_inj hθ ((ha (ρ' x)).symm.trans
        ((congrArg (fun y => νΓ y) (hρ' x)).trans ((hρ x).trans (hname _ x).symm)))
    -- the children
    have hsub := fun (A : S.Ty) (c : Var C A) =>
      ih c ((P.thin bnd' useName').scopeName (n.map Subtype.val) νΓ')
        (extThin (θ (n.map Subtype.val)) (Ren.appLift (ent (n.map Subtype.val)) ρs))
        (proof_scopeName_thin _ ha) (proof_scopeName_thin_surj _ hb)
    choose sub' hsub' using hsub
    refine ⟨Der.dom (P := P.thin bnd' useName') n C ch hk hpar hinj hsurj ρ'
      hρ'n κ hκ (fun A c => sub' A c), ?_⟩
    have e : ρ = ρ'.comp ρs := by
      funext A x
      exact (hρ' x).symm
    have hcomp : (Ren.id _).comp (Ren.appLift (ent (n.map Subtype.val)) ρ) =
        (Ren.appLift (ent (n.map Subtype.val)) ρ').comp
          (Ren.appLift (ent (n.map Subtype.val)) ρs) :=
      (congrArg (Ren.appLift (ent (n.map Subtype.val))) e).trans (Ren.appLift_comp _ _ _)
    have hD := (hG (n.map Subtype.val)).proof_ren κ _ _ _ hcomp
    refine hD.proof_plug_eqv ?_
    rw [hD.proof_tmr, Tmr.proof_rgn_ren_id]
    exact Rgn.Eqv.wh_congr (Rgn.Eqv.refl _) fun A c => hsub' A c

theorem Derives.proof_thin (hname : ∀ (n : P.Node) ⦃A : S.Ty⦄ (x : Var (P.use n) A),
      (useName' n x).map θ = P.useName n x)
    (hG : ∀ n, Blk.Dead (Ren.id _) (θ n) (G.blk n) (G'.blk n)) (h : P.Derives keep par) :
    (P.thin bnd' useName').Derives keep par := by
  obtain ⟨hroot, ⟨d⟩⟩ := h
  obtain ⟨d', -⟩ := Der.proof_exists_thin hname hG d (P.thin bnd' useName').inpName (Ren.id _)
    (fun _ _ => rfl) (fun _ y _ _ => ⟨y, rfl⟩)
  exact ⟨hroot, ⟨d'⟩⟩

theorem Der.proof_reg_thin (hname : ∀ (n : P.Node) ⦃A : S.Ty⦄ (x : Var (P.use n) A),
      (useName' n x).map θ = P.useName n x)
    (hG : ∀ n, Blk.Dead (Ren.id _) (θ n) (G.blk n) (G'.blk n)) (hroot : Rooted par)
    (d : P.Der keep par Γ P.inpName L P.exitName none)
    (d' : (P.thin bnd' useName').Der keep par Γ (P.thin bnd' useName').inpName L
      (P.thin bnd' useName').exitName none) :
    Rgn.Eqv (d.reg G) (d'.reg G') := by
  obtain ⟨d'', h⟩ := Der.proof_exists_thin hname hG d (P.thin bnd' useName').inpName (Ren.id _)
    (fun _ _ => rfl) (fun _ y _ _ => ⟨y, rfl⟩)
  have e : (d''.reg G').ren (Ren.appLift (ent ((none : Option (P.KLab keep)).map Subtype.val))
      (Ren.id Γ)) = d''.reg G' := Rgn.ren_id _
  rw [e] at h
  exact h.trans (Der.reg_eqv_of_same (P := P.thin bnd' useName') (G := G') hroot d'' d')

end Iface

end SSA.Ord
