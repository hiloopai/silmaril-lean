module

public import Silmaril.SSA.Krishnaswami.Trans.CSubst.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Trans/CSubst.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

variable {S : Sig}

namespace LTm

variable {Γ Γ' Δ Θ : Ctx S} {L : S.LTy} {P : S.CTy} {A B C : S.Ty}

theorem proof_ren_wk_lift_lift_subst (e : LTm S (C :: B :: Γ) L P) (v : Tm S .pure Γ A) :
    (e.ren Ren.wk.lift.lift).subst ((Subst.id Γ).cons v).lift.lift = e := by
  rw [subst_ren]
  have h : Subst.renL (Ren.wk (A := A)).lift.lift ((Subst.id Γ).cons v).lift.lift
      = Subst.id (C :: B :: Γ) := by
    rw [← Subst.lift_renL, ← Subst.lift_renL, Subst.renL_wk_cons, Subst.lift_id, Subst.lift_id]
  rw [h, subst_id]

theorem proof_let_wk₁_subst₁ (w : Tm S .pure (A :: Γ) B) (r : Reg S (B :: Γ) L) (v : Tm S .pure Γ A) :
    (LTm.let_ w r.wk₁).subst₁ v = .let_ (w.subst₁ v) r := by
  simp only [subst₁, LTm.subst, wk₁_subst_cons_id_lift]

theorem proof_case_wk₁_subst₁ (r₁ : Reg S (A :: Γ) L) (r₂ : Reg S (B :: Γ) L)
    (v : Tm S .pure Γ (.sum A B)) :
    (LTm.case (.var .z) r₁.wk₁ r₂.wk₁).subst₁ v = .case v r₁ r₂ := by
  simp only [subst₁, LTm.subst, wk₁_subst_cons_id_lift, Tm.subst, Subst.cons, Tm.up_pure]

theorem proof_abort_var_subst₁ (v : Tm S .pure Γ .zero) :
    (LTm.abort (L := L) (.var .z)).subst₁ v = .abort v := by
  simp only [subst₁, LTm.subst, Tm.subst, Subst.cons, Tm.up_pure]

theorem proof_ren_lift_subst_lift (r : LTm S (A :: Γ) L P) {ρ : Ren Γ Δ} {σ : Subst Δ Θ}
    {τ : Subst Γ Γ'} {ρ' : Ren Γ' Θ} (h : Subst.renL ρ σ = Subst.renR τ ρ') :
    (r.ren ρ.lift).subst σ.lift = (r.subst τ.lift).ren ρ'.lift := by
  rw [subst_ren, ren_subst, ← Subst.lift_renL, ← Subst.lift_renR, h]

theorem proof_wk₁_subst_lift_lift (r : LTm S (A :: Γ) L P) (σ : Subst Γ Δ) :
    (r.wk₁ (C := B)).subst σ.lift.lift = (r.subst σ.lift).wk₁ :=
  proof_ren_lift_subst_lift r (Subst.renL_wk_lift σ)

theorem proof_let_pair_subst₁_subst₁ (r : Reg S (.prod A B :: Γ) L) (v : Tm S .pure Γ A)
    (w : Tm S .pure Γ B) :
    ((LTm.let_ (.pair (.var (.s .z)) (.var .z)) (r.ren (Ren.wk.comp Ren.wk).lift)).subst₁
      w.wk).subst₁ v = .let_ (.pair v w) r := by
  have e : ((Tm.pair (.var (.s .z)) (.var .z) : Tm S .pure (B :: A :: Γ) _).subst₁ w.wk).subst₁ v
      = .pair v w := by
    have e₀ : Tm.subst ((Subst.id Γ).cons v) w.wk = w := Tm.subst₁_wk w v
    simp only [Tm.subst₁, Tm.subst, Subst.cons, Tm.up_pure, e₀]
    simp [Subst.id, Tm.subst, Subst.cons]
  have e' : (Subst.renL (Ren.wk.comp Ren.wk).lift ((Subst.id (A :: Γ)).cons w.wk).lift).comp
      ((Subst.id Γ).cons v).lift = Subst.id (.prod A B :: Γ) := by subst_ext
  simp only [Tm.subst₁] at e
  simp only [subst₁, LTm.subst, subst_ren, subst_subst]
  rw [e, e', subst_id]

theorem proof_letpair_subst₁_subst₁ (r : Reg S (C :: Γ) L) (v : Tm S .pure Γ (.prod A B))
    (w : Tm S .pure (B :: A :: Γ) C) :
    (LTm.letpair (.var .z) ((r.ren ((Ren.wk.comp Ren.wk).comp Ren.wk).lift).subst₁
      (w.ren Ren.wk.lift.lift))).subst₁ v
      = .letpair v ((r.ren (Ren.wk.comp Ren.wk).lift).subst₁ w) := by
  simp only [subst₁, LTm.subst, Tm.subst, Subst.cons, Tm.up_pure, subst_ren, subst_subst]
  congr 2
  funext D x
  cases x with
  | z =>
    simp only [Subst.comp, Subst.renL, Subst.cons, Ren.lift]
    rw [Tm.subst_ren, ← Subst.lift_renL, ← Subst.lift_renL, Subst.renL_wk_cons, Subst.lift_id,
      Subst.lift_id, Tm.subst_id]
  | s x => subst_simp

end LTm

namespace LEqv

variable {Γ Δ : Ctx S} {L : S.LTy} {P : S.CTy} {A B C : S.Ty}

open LTm

theorem proof_abort_subst₁ (r : Reg S (C :: Γ) L) (v : Tm S .pure Γ .zero) :
    LEqv (.abort v) (r.subst₁ (.abort v)) := by
  refine (LEqv.zero_eta v (r.wk₁.subst₁ (.abort (.var .z)))).trans (.of_eq ?_)
  simp only [LTm.subst₁, LTm.wk₁, LTm.subst_ren, LTm.subst_subst]
  congr 1
  funext D x
  cases x <;> simp [Subst.comp, Subst.renL, Subst.cons, Subst.id, Tm.subst, Ren.lift, Ren.wk]

theorem proof_case_subst₁ (r : Reg S (C :: Γ) L) (v : Tm S .pure Γ (.sum A B))
    (w₁ : Tm S .pure (A :: Γ) C) (w₂ : Tm S .pure (B :: Γ) C) :
    LEqv (.case v (r.wk₁.subst₁ w₁) (r.wk₁.subst₁ w₂)) (r.subst₁ (.case v w₁ w₂)) := by
  have h := LEqv.case_eta v (r.wk₁.subst₁ (.case (.var .z) w₁.wk₁ w₂.wk₁))
  have e : (r.wk₁.subst₁ (.case (.var .z) w₁.wk₁ w₂.wk₁)).subst₁ v = r.subst₁ (.case v w₁ w₂) := by
    simp only [LTm.subst₁, LTm.wk₁, LTm.subst_ren, LTm.subst_subst]
    congr 1
    funext D x
    cases x <;> simp [Subst.comp, Subst.renL, Subst.cons, Subst.id, Tm.subst, Ren.lift, Ren.wk,
      Tm.wk₁_subst_cons_lift]
  have e₁ : ∀ {X : S.Ty} (u : Tm S .pure (X :: Γ) (.sum A B)) (w : Tm S .pure (X :: Γ) C),
      VEqv (Tm.case u (w₁.wk₁.subst (Subst.wk.cons u).lift) (w₂.wk₁.subst (Subst.wk.cons u).lift))
        w →
      LEqv ((r.wk₁.subst₁ (.case (.var .z) w₁.wk₁ w₂.wk₁)).substTop u) (r.wk₁.subst₁ w) := by
    intro X u w hw
    simp only [LTm.subst₁, LTm.substTop, LTm.wk₁, LTm.subst_ren, LTm.subst_subst]
    refine LEqv.subst_congr r ?_
    intro D x
    cases x with
    | z =>
      simpa only [Subst.comp, Subst.renL, Subst.cons, Ren.lift, Tm.subst, Tm.up_pure] using hw
    | s x =>
      exact .of_eq (by
        simp [Subst.comp, Subst.renL, Subst.cons, Subst.id, Tm.subst, Ren.lift, Ren.wk, Subst.wk])
  refine (LEqv.case_congr (.refl v) (e₁ _ _ ?_) (e₁ _ _ ?_)).symm.trans (h.trans (.of_eq e))
  · refine (VEqv.case_beta_l _ _ _).trans (.of_eq ?_)
    rw [Tm.wk₁_subst_cons_lift, Tm.subst_wk_lift_eq, Tm.wk₁_subst₁_var]
  · refine (VEqv.case_beta_r _ _ _).trans (.of_eq ?_)
    rw [Tm.wk₁_subst_cons_lift, Tm.subst_wk_lift_eq, Tm.wk₁_subst₁_var]

theorem proof_letpair_subst₁ (r : Reg S (C :: Γ) L) (v : Tm S .pure Γ (.prod A B))
    (w : Tm S .pure (B :: A :: Γ) C) :
    LEqv (.letpair v ((r.ren (Ren.wk.comp Ren.wk).lift).subst₁ w)) (r.subst₁ (.letpair v w)) := by
  have h := LEqv.letpair_eta v (r.wk₁.subst₁ (.letpair (.var .z) (w.ren Ren.wk.lift.lift)))
  have e : (r.wk₁.subst₁ (.letpair (.var .z) (w.ren Ren.wk.lift.lift))).subst₁ v
      = r.subst₁ (.letpair v w) := by
    simp only [LTm.subst₁, LTm.wk₁, LTm.subst_ren, LTm.subst_subst]
    congr 1
    funext D x
    cases x with
    | z =>
      simp only [Subst.comp, Subst.renL, Subst.cons, Ren.lift, Tm.subst, Tm.up_pure]
      rw [Tm.subst_ren, ← Subst.lift_renL, ← Subst.lift_renL, Subst.renL_wk_cons, Subst.lift_id,
        Subst.lift_id, Tm.subst_id]
    | s x => simp [Subst.comp, Subst.renL, Subst.cons, Subst.id, Tm.subst, Ren.lift, Ren.wk]
  have e₁ : LEqv ((r.wk₁.subst₁ (.letpair (.var .z) (w.ren Ren.wk.lift.lift))).subst Subst.pair)
      ((r.ren (Ren.wk.comp Ren.wk).lift).subst₁ w) := by
    simp only [LTm.subst₁, LTm.wk₁, LTm.subst_ren, LTm.subst_subst]
    refine LEqv.subst_congr r ?_
    intro D x
    cases x with
    | z =>
      simp only [Subst.comp, Subst.renL, Subst.cons, Ren.lift, Tm.subst, Tm.up_pure, Subst.pair]
      refine (VEqv.pair_beta _ _ _).trans (.of_eq ?_)
      rw [Tm.subst_ren, ← Subst.lift_renL, ← Subst.lift_renL, Subst.renL_wk_cons, Tm.subst₂,
        Tm.subst_subst]
      refine Eq.trans (congrArg (fun σ => Tm.subst σ w) ?_) (Tm.subst_id w)
      subst_ext
    | s x =>
      exact .of_eq (by
        simp [Subst.comp, Subst.renL, Subst.cons, Subst.id, Tm.subst, Ren.lift, Ren.wk, Subst.pair,
          Subst.wk₂])
  exact (LEqv.letpair_congr (.refl v) e₁).symm.trans (h.trans (.of_eq e))

end LEqv

namespace Tm

variable {Γ Γ' Δ Θ : Ctx S} {A B C : S.Ty} {L : S.LTy} {ε : Eff}

open LTm

theorem proof_Cren_ren : {ε : Eff} → {Γ Γ' Δ : Ctx S} → {A : S.Ty} → {L : S.LTy} →
    (a : Tm S ε Γ A) → (ρ' : Ren Γ Γ') → (ρ : Ren Γ' Δ) → (r : Reg S (A :: Δ) L) →
    (a.ren ρ').Cren ρ r = a.Cren (ρ'.comp ρ) r
  | _, _, _, _, _, _, .var x, ρ', ρ, r => rfl
  | _, _, _, _, _, _, .pop p a, ρ', ρ, r => by simp only [Tm.ren, Tm.Cren, proof_Cren_ren a]
  | _, _, _, _, _, _, .eop f a, ρ', ρ, r => by simp only [Tm.ren, Tm.Cren, proof_Cren_ren a]
  | _, _, _, _, _, _, .let_ a b, ρ', ρ, r => by
      simp only [Tm.ren, Tm.Cren, proof_Cren_ren a, proof_Cren_ren b, Ren.lift_comp]
  | _, _, _, _, _, _, .unit, ρ', ρ, r => rfl
  | _, _, _, _, _, _, .pair a b, ρ', ρ, r => by
      simp only [Tm.ren, Tm.Cren, proof_Cren_ren a, proof_Cren_ren b, Ren.comp_assoc]
  | _, _, _, _, _, _, .letpair a b, ρ', ρ, r => by
      simp only [Tm.ren, Tm.Cren, proof_Cren_ren a, proof_Cren_ren b, Ren.lift_comp, Ren.comp_assoc]
  | _, _, _, _, _, _, .inl a, ρ', ρ, r => by simp only [Tm.ren, Tm.Cren, proof_Cren_ren a]
  | _, _, _, _, _, _, .inr a, ρ', ρ, r => by simp only [Tm.ren, Tm.Cren, proof_Cren_ren a]
  | _, _, _, _, _, _, .case a b c, ρ', ρ, r => by
      simp only [Tm.ren, Tm.Cren, proof_Cren_ren a, proof_Cren_ren b, proof_Cren_ren c, Ren.lift_comp,
        Ren.comp_assoc]
  | _, _, _, _, _, _, .abort a, ρ', ρ, r => by simp only [Tm.ren, Tm.Cren, proof_Cren_ren a]
  | _, _, _, _, _, _, .iter a b, ρ', ρ, r => by
      simp only [Tm.ren, Tm.Cren, proof_Cren_ren a, proof_Cren_ren b, Ren.lift_comp, Ren.comp_assoc]

theorem proof_ren_Cren : {ε : Eff} → {Γ Δ Θ : Ctx S} → {A : S.Ty} → {L : S.LTy} →
    (a : Tm S ε Γ A) → (ρ : Ren Γ Δ) → (r : Reg S (A :: Δ) L) → (ρ' : Ren Δ Θ) →
    (a.Cren ρ r).ren ρ' = a.Cren (ρ.comp ρ') (r.ren ρ'.lift)
  | _, _, _, _, _, _, .var x, ρ, r, ρ' => by
      simp only [Tm.Cren, LTm.ren_subst₁, Tm.ren, Ren.comp_apply]
  | _, _, _, _, _, _, .pop p a, ρ, r, ρ' => by
      simp only [Tm.Cren, proof_ren_Cren a, LTm.ren, Tm.ren, Ren.lift_z, LTm.wk₁, LTm.ren_ren,
        ← Ren.lift_comp, Ren.wk_comp_lift]
  | _, _, _, _, _, _, .eop f a, ρ, r, ρ' => by
      simp only [Tm.Cren, proof_ren_Cren a, LTm.ren, Tm.ren, Ren.lift_z, LTm.wk₁, LTm.ren_ren,
        ← Ren.lift_comp, Ren.wk_comp_lift]
  | _, _, _, _, _, _, .let_ a b, ρ, r, ρ' => by
      simp only [Tm.Cren, proof_ren_Cren a, proof_ren_Cren b, LTm.wk₁,
        LTm.ren_ren, ← Ren.lift_comp, Ren.wk_comp_lift]
  | _, _, _, _, _, _, .unit, ρ, r, ρ' => by
      simp only [Tm.Cren, LTm.ren_subst₁, Tm.ren]
  | _, _, _, _, _, _, .pair a b, ρ, r, ρ' => by
      simp only [Tm.Cren, proof_ren_Cren a, proof_ren_Cren b, LTm.ren, Tm.ren, Ren.lift_z, Ren.lift_s,
        LTm.ren_ren, ← Ren.lift_comp]
      rfl
  | _, _, _, _, _, _, .letpair a b, ρ, r, ρ' => by
      simp only [Tm.Cren, proof_ren_Cren a, proof_ren_Cren b, LTm.ren, Tm.ren, Ren.lift_z, LTm.ren_ren, ← Ren.lift_comp]
      rfl
  | _, _, _, _, _, _, .inl a, ρ, r, ρ' => by
      simp only [Tm.Cren, proof_ren_Cren a, LTm.ren, Tm.ren, Ren.lift_z, LTm.wk₁, LTm.ren_ren,
        ← Ren.lift_comp, Ren.wk_comp_lift]
  | _, _, _, _, _, _, .inr a, ρ, r, ρ' => by
      simp only [Tm.Cren, proof_ren_Cren a, LTm.ren, Tm.ren, Ren.lift_z, LTm.wk₁, LTm.ren_ren,
        ← Ren.lift_comp, Ren.wk_comp_lift]
  | _, _, _, _, _, _, .case a b c, ρ, r, ρ' => by
      simp only [Tm.Cren, proof_ren_Cren a, proof_ren_Cren b, proof_ren_Cren c, LTm.ren, Tm.ren, Ren.lift_z,
        LTm.wk₁, LTm.ren_ren, ← Ren.lift_comp, Ren.wk_comp_lift]
      rfl
  | _, _, _, _, _, _, .abort a, ρ, r, ρ' => by
      simp only [Tm.Cren, proof_ren_Cren a, LTm.ren, Tm.ren, Ren.lift_z]
  | _, _, _, _, _, _, .iter a b, ρ, r, ρ' => by
      simp only [Tm.Cren, proof_ren_Cren a, proof_ren_Cren b, LTm.ren, Tm.ren, Ren.lift_z, LTm.wk₁,
        LTm.ren_ren, ← Ren.lift_comp, Ren.wk_comp_lift]
      rfl

theorem proof_Cren_up {ε : Eff} : {Γ Δ : Ctx S} → {A : S.Ty} → {L : S.LTy} →
    (a : Tm S .pure Γ A) → (ρ : Ren Γ Δ) → (r : Reg S (A :: Δ) L) →
    (a.up (ε := ε)).Cren ρ r = a.Cren ρ r
  | _, _, _, _, .var x, ρ, r => by simp only [Tm.up, Tm.Cren]
  | _, _, _, _, .pop p a, ρ, r => by simp only [Tm.up, Tm.Cren, proof_Cren_up a]
  | _, _, _, _, .let_ a b, ρ, r => by simp only [Tm.up, Tm.Cren, proof_Cren_up a, proof_Cren_up b]
  | _, _, _, _, .unit, ρ, r => by simp only [Tm.up, Tm.Cren]
  | _, _, _, _, .pair a b, ρ, r => by simp only [Tm.up, Tm.Cren, proof_Cren_up a, proof_Cren_up b]
  | _, _, _, _, .letpair a b, ρ, r => by simp only [Tm.up, Tm.Cren, proof_Cren_up a, proof_Cren_up b]
  | _, _, _, _, .inl a, ρ, r => by simp only [Tm.up, Tm.Cren, proof_Cren_up a]
  | _, _, _, _, .inr a, ρ, r => by simp only [Tm.up, Tm.Cren, proof_Cren_up a]
  | _, _, _, _, .case a b c, ρ, r => by
      simp only [Tm.up, Tm.Cren, proof_Cren_up a, proof_Cren_up b, proof_Cren_up c]
  | _, _, _, _, .abort a, ρ, r => by simp only [Tm.up, Tm.Cren, proof_Cren_up a]

theorem proof_Cren_case' (a : Tm S ε Γ (.sum A B)) (b : Tm S ε (A :: Γ) C) (c : Tm S ε (B :: Γ) C)
    (ρ : Ren Γ Δ) (r : Reg S (C :: Δ) L) :
    LEqv ((Tm.case a b c).Cren ρ r)
      (a.Cren ρ (.case (.var .z) (b.Cren ρ.lift r.wk₁).wk₁ (c.Cren ρ.lift r.wk₁).wk₁)) := by
  refine (Cren_case a b c ρ r).trans (.of_eq ?_)
  simp only [LTm.wk₁, proof_ren_Cren, LTm.ren_ren, ← Ren.lift_comp, Ren.wk_comp_lift]

theorem proof_Cren_pure : {Γ Δ : Ctx S} → {A : S.Ty} → {L : S.LTy} → (a : Tm S .pure Γ A) →
    (ρ : Ren Γ Δ) → (r : Reg S (A :: Δ) L) → LEqv (a.Cren ρ r) (r.subst₁ (a.ren ρ))
  | _, _, _, _, .var x, ρ, r => .refl _
  | _, _, _, _, .unit, ρ, r => .refl _
  | _, _, _, _, .pop p a, ρ, r => by
      refine (proof_Cren_pure a ρ _).trans ?_
      rw [proof_let_wk₁_subst₁]
      simpa only [Tm.subst₁, Tm.subst, Subst.cons, Tm.up_pure, Tm.ren] using
        LEqv.let_beta (.pop p (a.ren ρ)) r
  | _, _, _, _, .inl a, ρ, r => by
      refine (proof_Cren_pure a ρ _).trans ?_
      rw [proof_let_wk₁_subst₁]
      simpa only [Tm.subst₁, Tm.subst, Subst.cons, Tm.up_pure, Tm.ren] using
        LEqv.let_beta (.inl (a.ren ρ)) r
  | _, _, _, _, .inr a, ρ, r => by
      refine (proof_Cren_pure a ρ _).trans ?_
      rw [proof_let_wk₁_subst₁]
      simpa only [Tm.subst₁, Tm.subst, Subst.cons, Tm.up_pure, Tm.ren] using
        LEqv.let_beta (.inr (a.ren ρ)) r
  | _, _, _, _, .let_ a b, ρ, r => by
      refine (Cren_congr a ρ (proof_Cren_pure b ρ.lift r.wk₁)).trans ((proof_Cren_pure a ρ _).trans ?_)
      rw [← LTm.substTop_eq, LTm.substTop_subst₁]
      exact LEqv.subst₁_congr r (VEqv.let_beta _ _).symm
  | _, _, _, _, .pair (A := A) a b, ρ, r => by
      refine (Cren_congr a ρ (proof_Cren_pure b (ρ.comp Ren.wk) _)).trans ((proof_Cren_pure a ρ _).trans ?_)
      have e : b.ren (ρ.comp (Ren.wk (A := A))) = (b.ren ρ).wk := (Tm.ren_ren b ρ Ren.wk).symm
      rw [e, proof_let_pair_subst₁_subst₁]
      exact LEqv.let_beta _ _
  | _, _, _, _, .letpair (A := A) (B := B) a b, ρ, r => by
      refine (Cren_congr a ρ (.letpair_congr (.refl _) (proof_Cren_pure b _ _))).trans
        ((proof_Cren_pure a ρ _).trans ?_)
      have e : b.ren (ρ.comp (Ren.wk (A := .prod A B))).lift.lift
          = (b.ren ρ.lift.lift).ren Ren.wk.lift.lift := by
        rw [Tm.ren_ren, Ren.lift_comp, Ren.lift_comp]
      rw [e, proof_letpair_subst₁_subst₁]
      exact LEqv.proof_letpair_subst₁ r _ _
  | _, _, _, _, .case a b c, ρ, r => by
      refine (proof_Cren_case' a b c ρ r).trans ?_
      refine (Cren_congr a ρ (.case_congr (.refl _) (proof_Cren_pure b ρ.lift r.wk₁).wk₁
        (proof_Cren_pure c ρ.lift r.wk₁).wk₁)).trans ((proof_Cren_pure a ρ _).trans ?_)
      rw [proof_case_wk₁_subst₁]
      exact LEqv.proof_case_subst₁ r _ _ _
  | _, _, _, _, .abort a, ρ, r => by
      refine (proof_Cren_pure a ρ _).trans ?_
      rw [proof_abort_var_subst₁]
      exact LEqv.proof_abort_subst₁ r _

theorem proof_Cren_up_pure (a : Tm S .pure Γ A) (ρ : Ren Γ Δ) (r : Reg S (A :: Δ) L) :
    LEqv ((a.up (ε := ε)).Cren ρ r) (r.subst₁ (a.ren ρ)) := by
  rw [proof_Cren_up]; exact proof_Cren_pure a ρ r

theorem proof_Cren_subst_gen : {ε : Eff} → {Γ Γ' Δ Θ : Ctx S} → {B : S.Ty} → {L : S.LTy} →
    (b : Tm S ε Γ B) → (ρ : Ren Γ Δ) → (σ : Subst Δ Θ) → (r : Reg S (B :: Δ) L) →
    (ρ' : Ren Γ' Θ) → (τ : Subst Γ Γ') → Subst.renL ρ σ = Subst.renR τ ρ' →
    LEqv ((b.Cren ρ r).subst σ) ((b.subst τ).Cren ρ' (r.subst σ.lift))
  | _, _, _, _, _, _, _, .var x, ρ, σ, r, ρ', τ, h => by
      have e : (τ x).ren ρ' = σ (ρ x) := (congrFun (congrFun h _) x).symm
      simp only [Tm.Cren, Tm.subst, LTm.subst_subst₁, Tm.up_pure]
      refine ((proof_Cren_up_pure _ _ _).trans (.of_eq ?_)).symm
      rw [e]
  | _, _, _, _, _, _, _, .unit, ρ, σ, r, ρ', τ, h => by
      simp only [Tm.Cren, Tm.subst, LTm.subst_subst₁]
      exact .refl _
  | _, _, _, _, _, _, _, .pop p a, ρ, σ, r, ρ', τ, h => by
      simp only [Tm.Cren, Tm.subst]
      refine (proof_Cren_subst_gen a ρ σ _ ρ' τ h).trans (.of_eq ?_)
      simp only [LTm.subst, Tm.subst, Subst.lift, Tm.up, proof_wk₁_subst_lift_lift]
  | _, _, _, _, _, _, _, .eop f a, ρ, σ, r, ρ', τ, h => by
      simp only [Tm.Cren, Tm.subst]
      refine (proof_Cren_subst_gen a ρ σ _ ρ' τ h).trans (.of_eq ?_)
      simp only [LTm.subst, Tm.subst, Subst.lift, Tm.up, proof_wk₁_subst_lift_lift]
  | _, _, _, _, _, _, _, .inl a, ρ, σ, r, ρ', τ, h => by
      simp only [Tm.Cren, Tm.subst]
      refine (proof_Cren_subst_gen a ρ σ _ ρ' τ h).trans (.of_eq ?_)
      simp only [LTm.subst, Tm.subst, Subst.lift, Tm.up, proof_wk₁_subst_lift_lift]
  | _, _, _, _, _, _, _, .inr a, ρ, σ, r, ρ', τ, h => by
      simp only [Tm.Cren, Tm.subst]
      refine (proof_Cren_subst_gen a ρ σ _ ρ' τ h).trans (.of_eq ?_)
      simp only [LTm.subst, Tm.subst, Subst.lift, Tm.up, proof_wk₁_subst_lift_lift]
  | _, _, _, _, _, _, _, .abort a, ρ, σ, r, ρ', τ, h => by
      simp only [Tm.Cren, Tm.subst]
      refine (proof_Cren_subst_gen a ρ σ _ ρ' τ h).trans (.of_eq ?_)
      simp only [LTm.subst, Tm.subst, Subst.lift, Tm.up]
  | _, _, _, _, _, _, _, .let_ a b, ρ, σ, r, ρ', τ, h => by
      simp only [Tm.Cren, Tm.subst]
      refine (proof_Cren_subst_gen a ρ σ _ ρ' τ h).trans (Cren_congr _ _ ?_)
      refine (proof_Cren_subst_gen b ρ.lift σ.lift _ ρ'.lift τ.lift (Subst.sq_lift h)).trans (.of_eq ?_)
      rw [proof_wk₁_subst_lift_lift]
  | _, _, _, _, _, _, _, .pair a b, ρ, σ, r, ρ', τ, h => by
      simp only [Tm.Cren, Tm.subst]
      refine (proof_Cren_subst_gen a ρ σ _ ρ' τ h).trans (Cren_congr _ _ ?_)
      refine (proof_Cren_subst_gen b (ρ.comp Ren.wk) σ.lift _ (ρ'.comp Ren.wk) τ (Subst.sq_wk h)).trans
        (.of_eq ?_)
      simp only [LTm.subst, Tm.subst, Subst.lift, Tm.up, Tm.ren, Ren.wk_apply,
        proof_ren_lift_subst_lift _ (Subst.sq_wk_wk σ)]
  | _, _, _, _, _, _, _, .letpair a b, ρ, σ, r, ρ', τ, h => by
      simp only [Tm.Cren, Tm.subst]
      refine (proof_Cren_subst_gen a ρ σ _ ρ' τ h).trans (Cren_congr _ _ ?_)
      simp only [LTm.subst, Tm.subst, Subst.lift, Tm.up]
      refine .letpair_congr (.refl _) ?_
      refine (proof_Cren_subst_gen b _ _ _ (ρ'.comp Ren.wk).lift.lift τ.lift.lift
        (Subst.sq_lift (Subst.sq_lift (Subst.sq_wk h)))).trans (.of_eq ?_)
      rw [proof_ren_lift_subst_lift _ (Subst.sq_wk_wk_wk σ)]
  | _, _, _, _, _, _, _, .case (A := A) (B := B) a b c, ρ, σ, r, ρ', τ, h => by
      have ihb := proof_Cren_subst_gen b (ρ.comp (Ren.wk (A := .sum A B))).lift σ.lift.lift
        (.app .stoup (.var .z)) (ρ'.comp Ren.wk).lift τ.lift (Subst.sq_lift (Subst.sq_wk h))
      have ihc := proof_Cren_subst_gen c (ρ.comp (Ren.wk (A := .sum A B))).lift σ.lift.lift
        (.app .stoup (.var .z)) (ρ'.comp Ren.wk).lift τ.lift (Subst.sq_lift (Subst.sq_wk h))
      simp only [Tm.Cren, Tm.subst]
      refine (proof_Cren_subst_gen a ρ σ _ ρ' τ h).trans (Cren_congr _ _ ?_)
      simp only [LTm.subst, Tm.subst, Subst.lift, Tm.up, proof_wk₁_subst_lift_lift] at ihb ihc ⊢
      exact .slet_congr (.refl _) (.case_congr (.refl _) ihb ihc)
  | _, _, _, _, _, _, _, .iter (A := A) a b, ρ, σ, r, ρ', τ, h => by
      simp only [Tm.Cren, Tm.subst]
      refine (proof_Cren_subst_gen a ρ σ _ ρ' τ h).trans (Cren_congr _ _ ?_)
      have ih := proof_Cren_subst_gen b (ρ.comp (Ren.wk (A := A))).lift σ.lift.lift
        (.case (.var .z) (.app (.fst .stoup) (.var .z)) (.app (.snd .stoup) (.var .z)))
        (ρ'.comp Ren.wk).lift τ.lift (Subst.sq_lift (Subst.sq_wk h))
      simp only [LTm.subst, Tm.subst, Subst.lift, Tm.up, proof_wk₁_subst_lift_lift] at ih ⊢
      exact .app_congr (.fix_congr (.refl _) (.lam_congr ih)) (.refl _)

end Tm

end SSA
