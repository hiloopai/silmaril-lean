module

public import Silmaril.SSA.Krishnaswami.Ord.Shrink.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ord/Shrink.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA.Ord

open Flow

variable {S : Sig}

theorem Tmr.proof_ren_comp {J K K' : Ctx S} (κ : Ren J K) (κ' : Ren K K') : {Γ Δ Θ : Ctx S} →
    (ρ : Ren Γ Δ) → (ρ' : Ren Δ Θ) → (τ : Tmr S Γ J) →
    (τ.ren κ ρ).ren κ' ρ' = τ.ren (κ.comp κ') (ρ.comp ρ')
  | _, _, _, _, _, .br _ v => by simp only [Tmr.ren, Val.ren_ren]; rfl
  | _, _, _, ρ, ρ', .case v τ₁ τ₂ => by
      simp only [Tmr.ren, Val.ren_ren, Ren.lift_comp, Tmr.proof_ren_comp κ κ' ρ.lift ρ'.lift]
  | _, _, _, _, _, .abort v => by simp only [Tmr.ren, Val.ren_ren]

theorem Blk.proof_ren_comp {J K K' : Ctx S} (κ : Ren J K) (κ' : Ren K K') : {Γ Γ' Γ'' Δ : Ctx S} →
    (ρ : Ren Γ Γ') → (ρ' : Ren Γ' Γ'') → (β : Blk S Γ Δ J) →
    (β.ren κ ρ).ren κ' ρ' = β.ren (κ.comp κ') (ρ.comp ρ')
  | _, _, _, _, _, _, .end_ τ => by simp only [Blk.ren, Tmr.proof_ren_comp]
  | _, _, _, _, ρ, ρ', .let_ v β => by
      simp only [Blk.ren, Val.ren_ren, Ren.lift_comp, Blk.proof_ren_comp κ κ' ρ.lift ρ'.lift]
  | _, _, _, _, ρ, ρ', .pop p v β => by
      simp only [Blk.ren, Val.ren_ren, Ren.lift_comp, Blk.proof_ren_comp κ κ' ρ.lift ρ'.lift]
  | _, _, _, _, ρ, ρ', .eop f v β => by
      simp only [Blk.ren, Val.ren_ren, Ren.lift_comp, Blk.proof_ren_comp κ κ' ρ.lift ρ'.lift]
  | _, _, _, _, ρ, ρ', .letpair v β => by
      simp only [Blk.ren, Val.ren_ren, Ren.lift_comp, Blk.proof_ren_comp κ κ' ρ.lift.lift ρ'.lift.lift]

namespace Iface

variable {Γ L : Ctx S}

variable {P : Iface S Γ L} {use' : P.Node → Ctx S} {ι : ∀ n, Ren (use' n) (P.use n)}
  {keep : Lab P.N → Prop} {par : P.KLab keep → Option (P.KLab keep)}

theorem proof_entName_shrink (n : P.Node) ⦃A : S.Ty⦄ (e : Var (ent n) A) :
    (P.shrink use' ι).entName n e = P.entName n e := by
  rcases n with _ | ⟨B, ℓ⟩
  · cases e
  · cases e with
    | z => rfl
    | s e => cases e

theorem proof_scopeName_shrink (n : P.Node) {Γs : Ctx S} {ν ν' : ∀ ⦃A : S.Ty⦄, Var Γs A → P.VarName A}
    (h : ∀ ⦃A : S.Ty⦄ (x : Var Γs A), ν' x = ν x) ⦃A : S.Ty⦄
    (x : Var (ext (ent n ++ Γs) (P.bnd n)) A) :
    (P.shrink use' ι).scopeName n ν' x = P.scopeName n ν x := by
  rcases Var.ext_cases (P.bnd n) x with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · rcases Var.app_cases (ent n) y with ⟨e, rfl⟩ | ⟨z, rfl⟩
    · exact ((scopeName_extL_appL (P := P.shrink use' ι) n ν' e).trans (proof_entName_shrink n e)).trans
        (scopeName_extL_appL n ν e).symm
    · exact ((scopeName_extL_appR (P := P.shrink use' ι) n ν' z).trans (h z)).trans
        (scopeName_extL_appR n ν z).symm
  · exact (scopeName_extR (P := P.shrink use' ι) n ν' y).trans (scopeName_extR n ν y).symm

end Iface

section Strengthen

variable {Γ Γ' : Ctx S}

theorem proof_cover_lift {ι : Ren Γ' Γ} {A : S.Ty} {q : ∀ ⦃B : S.Ty⦄, Var (A :: Γ) B → Prop}
    (h : ∀ ⦃B : S.Ty⦄ (x : Var Γ B), q (.s x) → ∃ y, ι y = x) ⦃B : S.Ty⦄ (x : Var (A :: Γ) B)
    (hx : q x) : ∃ y, ι.lift y = x := by
  cases x with
  | z => exact ⟨.z, rfl⟩
  | s x =>
    obtain ⟨y, rfl⟩ := h x hx
    exact ⟨.s y, rfl⟩

theorem Val.proof_strengthen (ι : Ren Γ' Γ) : {A : S.Ty} → (v : Val S Γ A) →
    (∀ ⦃B : S.Ty⦄ (x : Var Γ B), v.FV x → ∃ y, ι y = x) → ∃ v' : Val S Γ' A, v'.ren ι = v
  | _, .var x, h => by
      obtain ⟨y, rfl⟩ := h x rfl
      exact ⟨.var y, rfl⟩
  | _, .unit, _ => ⟨.unit, rfl⟩
  | _, .pair v w, h => by
      obtain ⟨v', rfl⟩ := Val.proof_strengthen ι v fun _ x hx => h x (.inl hx)
      obtain ⟨w', rfl⟩ := Val.proof_strengthen ι w fun _ x hx => h x (.inr hx)
      exact ⟨.pair v' w', rfl⟩
  | _, .inl v, h => by
      obtain ⟨v', rfl⟩ := Val.proof_strengthen ι v h
      exact ⟨.inl v', rfl⟩
  | _, .inr v, h => by
      obtain ⟨v', rfl⟩ := Val.proof_strengthen ι v h
      exact ⟨.inr v', rfl⟩

theorem Tmr.proof_strengthen {J : Ctx S} : {Γ Γ' : Ctx S} → (ι : Ren Γ' Γ) → (τ : Tmr S Γ J) →
    (∀ ⦃B : S.Ty⦄ (x : Var Γ B), τ.FV x → ∃ y, ι y = x) →
    ∃ τ' : Tmr S Γ' J, τ'.ren (Ren.id J) ι = τ
  | _, _, ι, .br ℓ v, h => by
      obtain ⟨v', rfl⟩ := Val.proof_strengthen ι v h
      exact ⟨.br ℓ v', rfl⟩
  | _, _, ι, .case v τ₁ τ₂, h => by
      obtain ⟨v', rfl⟩ := Val.proof_strengthen ι v fun _ x hx => h x (.inl hx)
      obtain ⟨τ₁', rfl⟩ := Tmr.proof_strengthen ι.lift τ₁
        (proof_cover_lift (q := fun _ x => τ₁.FV x) fun _ x hx => h x (.inr (.inl hx)))
      obtain ⟨τ₂', rfl⟩ := Tmr.proof_strengthen ι.lift τ₂
        (proof_cover_lift (q := fun _ x => τ₂.FV x) fun _ x hx => h x (.inr (.inr hx)))
      exact ⟨.case v' τ₁' τ₂', rfl⟩
  | _, _, ι, .abort v, h => by
      obtain ⟨v', rfl⟩ := Val.proof_strengthen ι v h
      exact ⟨.abort v', rfl⟩

theorem Blk.proof_strengthen {J : Ctx S} : {Γ Γ' Δ : Ctx S} → (ι : Ren Γ' Γ) → (β : Blk S Γ Δ J) →
    (∀ ⦃B : S.Ty⦄ (x : Var Γ B), β.FV x → ∃ y, ι y = x) →
    ∃ β' : Blk S Γ' Δ J, β'.ren (Ren.id J) ι = β
  | _, _, _, ι, .end_ τ, h => by
      obtain ⟨τ', rfl⟩ := Tmr.proof_strengthen ι τ h
      exact ⟨.end_ τ', rfl⟩
  | _, _, _, ι, .let_ v β, h => by
      obtain ⟨v', rfl⟩ := Val.proof_strengthen ι v fun _ x hx => h x (.inl hx)
      obtain ⟨β', rfl⟩ := Blk.proof_strengthen ι.lift β
        (proof_cover_lift (q := fun _ x => β.FV x) fun _ x hx => h x (.inr hx))
      exact ⟨.let_ v' β', rfl⟩
  | _, _, _, ι, .pop p v β, h => by
      obtain ⟨v', rfl⟩ := Val.proof_strengthen ι v fun _ x hx => h x (.inl hx)
      obtain ⟨β', rfl⟩ := Blk.proof_strengthen ι.lift β
        (proof_cover_lift (q := fun _ x => β.FV x) fun _ x hx => h x (.inr hx))
      exact ⟨.pop p v' β', rfl⟩
  | _, _, _, ι, .eop f v β, h => by
      obtain ⟨v', rfl⟩ := Val.proof_strengthen ι v fun _ x hx => h x (.inl hx)
      obtain ⟨β', rfl⟩ := Blk.proof_strengthen ι.lift β
        (proof_cover_lift (q := fun _ x => β.FV x) fun _ x hx => h x (.inr hx))
      exact ⟨.eop f v' β', rfl⟩
  | _, _, _, ι, .letpair v β, h => by
      obtain ⟨v', rfl⟩ := Val.proof_strengthen ι v fun _ x hx => h x (.inl hx)
      obtain ⟨β', rfl⟩ := Blk.proof_strengthen ι.lift.lift β
        (proof_cover_lift (q := fun _ x => β.FV x)
          (proof_cover_lift (q := fun _ x => β.FV (.s x)) fun _ x hx => h x (.inr hx)))
      exact ⟨.letpair v' β', rfl⟩

theorem Val.proof_FV_of_ren (ρ : Ren Γ' Γ) {B : S.Ty} (y : Var Γ B) : {A : S.Ty} → (v : Val S Γ' A) →
    (v.ren ρ).FV y → ∃ x, v.FV x ∧ ρ x = y
  | _, .var x, h => by
      cases h
      exact ⟨x, rfl, rfl⟩
  | _, .unit, h => h.elim
  | _, .pair v w, h => by
      rcases h with h | h
      · obtain ⟨x, hx, e⟩ := Val.proof_FV_of_ren ρ y v h
        exact ⟨x, .inl hx, e⟩
      · obtain ⟨x, hx, e⟩ := Val.proof_FV_of_ren ρ y w h
        exact ⟨x, .inr hx, e⟩
  | _, .inl v, h => Val.proof_FV_of_ren ρ y v h
  | _, .inr v, h => Val.proof_FV_of_ren ρ y v h

theorem proof_lift_s_inv {ρ : Ren Γ' Γ} {A B : S.Ty} {q : Var (A :: Γ') B → Prop} {y : Var Γ B}
    (h : ∃ x, q x ∧ ρ.lift x = .s y) : ∃ x, q (.s x) ∧ ρ x = y := by
  obtain ⟨x, hx, e⟩ := h
  cases x with
  | z => cases e
  | s x => exact ⟨x, hx, Var.s.inj e⟩

theorem Tmr.proof_FV_of_ren {J K : Ctx S} (κ : Ren J K) {B : S.Ty} : {Γ Γ' : Ctx S} → (ρ : Ren Γ' Γ) →
    (y : Var Γ B) → (τ : Tmr S Γ' J) → (τ.ren κ ρ).FV y → ∃ x, τ.FV x ∧ ρ x = y
  | _, _, ρ, y, .br _ v, h => Val.proof_FV_of_ren ρ y v h
  | _, _, ρ, y, .case v τ₁ τ₂, h => by
      rcases h with h | h | h
      · obtain ⟨x, hx, e⟩ := Val.proof_FV_of_ren ρ y v h
        exact ⟨x, .inl hx, e⟩
      · obtain ⟨x, hx, e⟩ := proof_lift_s_inv (Tmr.proof_FV_of_ren κ ρ.lift (.s y) τ₁ h)
        exact ⟨x, .inr (.inl hx), e⟩
      · obtain ⟨x, hx, e⟩ := proof_lift_s_inv (Tmr.proof_FV_of_ren κ ρ.lift (.s y) τ₂ h)
        exact ⟨x, .inr (.inr hx), e⟩
  | _, _, ρ, y, .abort v, h => Val.proof_FV_of_ren ρ y v h

theorem Blk.proof_FV_of_ren {J K : Ctx S} (κ : Ren J K) {B : S.Ty} : {Γ Γ' Δ : Ctx S} →
    (ρ : Ren Γ' Γ) → (y : Var Γ B) → (β : Blk S Γ' Δ J) → (β.ren κ ρ).FV y →
    ∃ x, β.FV x ∧ ρ x = y
  | _, _, _, ρ, y, .end_ τ, h => Tmr.proof_FV_of_ren κ ρ y τ h
  | _, _, _, ρ, y, .let_ v β, h => by
      rcases h with h | h
      · obtain ⟨x, hx, e⟩ := Val.proof_FV_of_ren ρ y v h
        exact ⟨x, .inl hx, e⟩
      · obtain ⟨x, hx, e⟩ := proof_lift_s_inv (Blk.proof_FV_of_ren κ ρ.lift (.s y) β h)
        exact ⟨x, .inr hx, e⟩
  | _, _, _, ρ, y, .pop _ v β, h => by
      rcases h with h | h
      · obtain ⟨x, hx, e⟩ := Val.proof_FV_of_ren ρ y v h
        exact ⟨x, .inl hx, e⟩
      · obtain ⟨x, hx, e⟩ := proof_lift_s_inv (Blk.proof_FV_of_ren κ ρ.lift (.s y) β h)
        exact ⟨x, .inr hx, e⟩
  | _, _, _, ρ, y, .eop _ v β, h => by
      rcases h with h | h
      · obtain ⟨x, hx, e⟩ := Val.proof_FV_of_ren ρ y v h
        exact ⟨x, .inl hx, e⟩
      · obtain ⟨x, hx, e⟩ := proof_lift_s_inv (Blk.proof_FV_of_ren κ ρ.lift (.s y) β h)
        exact ⟨x, .inr hx, e⟩
  | _, _, _, ρ, y, .letpair v β, h => by
      rcases h with h | h
      · obtain ⟨x, hx, e⟩ := Val.proof_FV_of_ren ρ y v h
        exact ⟨x, .inl hx, e⟩
      · obtain ⟨x, hx, e⟩ :=
          proof_lift_s_inv (proof_lift_s_inv (Blk.proof_FV_of_ren κ ρ.lift.lift (.s (.s y)) β h))
        exact ⟨x, .inr hx, e⟩

end Strengthen

namespace Prog

variable {Γ L : Ctx S} {P : Iface S Γ L} (G : Prog P)

theorem proof_fvRen_range (n : P.Node) ⦃A : S.Ty⦄ (x : Var (P.use n) A) :
    (∃ c, G.fvRen n c = x) ↔ (G.blk n).FV (Var.appR (ent n) x) :=
  ⟨fun ⟨c, hc⟩ => hc ▸ (G.exists_fv n).choose_spec.choose_spec.2.1 c,
    (G.exists_fv n).choose_spec.choose_spec.2.2 x⟩

theorem proof_exists_fv_blk (n : P.Node) :
    ∃ β' : Blk S (ent n ++ G.fvCtx n) (P.bnd n) (P.jmp n),
      β'.ren (Ren.id _) (Ren.appLift (ent n) (G.fvRen n)) = G.blk n := by
  refine Blk.proof_strengthen _ (G.blk n) fun B x hx => ?_
  rcases Var.app_cases (ent n) x with ⟨e, rfl⟩ | ⟨x, rfl⟩
  · exact ⟨e.appL, Ren.appLift_appL _ e⟩
  · obtain ⟨c, rfl⟩ := (G.proof_fvRen_range n x).2 hx
    exact ⟨Var.appR (ent n) c, Ren.appLift_appR _ _ c⟩

end Prog

end SSA.Ord
