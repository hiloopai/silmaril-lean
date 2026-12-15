module

public import Silmaril.SSA.Krishnaswami.Trans.EmbedSubst.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Trans/EmbedSubst.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

variable {S : Sig}

namespace EEC

private theorem Ren.lift_comp' {Γ Γ' Γ'' : Ctx S} {A : VTy S.Base} (ρ : Ren Γ Γ')
    (ρ' : Ren Γ' Γ'') : ρ.lift.comp ρ'.lift = (ρ.comp ρ').lift (A := A) := by
  funext B x; cases x <;> rfl

mutual
private theorem Val.ren_ren' : {Γ Γ' Γ'' : Ctx S} → {A : VTy S.Base} → (ρ : Ren Γ Γ') →
    (ρ' : Ren Γ' Γ'') → (v : Val S Γ A) → (v.ren ρ).ren ρ' = v.ren (ρ.comp ρ')
  | _, _, _, _, _, _, .var x => rfl
  | _, _, _, _, _, _, .unit => rfl
  | _, _, _, _, ρ, ρ', .pair v w => by
    simp only [Val.ren, Val.ren_ren' ρ ρ' v, Val.ren_ren' ρ ρ' w]
  | _, _, _, _, ρ, ρ', .pop p v => by
    simp only [Val.ren, Val.ren_ren' ρ ρ' v]
  | _, _, _, _, ρ, ρ', .inl v => by
    simp only [Val.ren, Val.ren_ren' ρ ρ' v]
  | _, _, _, _, ρ, ρ', .inr v => by
    simp only [Val.ren, Val.ren_ren' ρ ρ' v]
  | _, _, _, _, ρ, ρ', .llam t => by
    simp only [Val.ren, Cmp.ren_ren' ρ ρ' t]
  | _, _, _, _, ρ, ρ', .let_ v w => by
    simp only [Val.ren, Ren.lift_comp', Val.ren_ren' ρ ρ' v, Val.ren_ren' ρ.lift ρ'.lift w]
  | _, _, _, _, ρ, ρ', .letpair v w => by
    simp only [Val.ren, Ren.lift_comp', Val.ren_ren' ρ ρ' v, Val.ren_ren' ρ.lift.lift ρ'.lift.lift w]
  | _, _, _, _, ρ, ρ', .case v w w' => by
    simp only [Val.ren, Ren.lift_comp', Val.ren_ren' ρ ρ' v, Val.ren_ren' ρ.lift ρ'.lift w, Val.ren_ren' ρ.lift ρ'.lift w']
  | _, _, _, _, ρ, ρ', .abort v => by
    simp only [Val.ren, Val.ren_ren' ρ ρ' v]
private theorem Cmp.ren_ren' : {Γ Γ' Γ'' : Ctx S} → {Δ : Stoup S} → {P : CTy S.Base} →
    (ρ : Ren Γ Γ') → (ρ' : Ren Γ' Γ'') → (t : Cmp S Γ Δ P) → (t.ren ρ).ren ρ' = t.ren (ρ.comp ρ')
  | _, _, _, _, _, ρ, ρ', .let_ v t => by
    simp only [Cmp.ren, Ren.lift_comp', Val.ren_ren' ρ ρ' v, Cmp.ren_ren' ρ.lift ρ'.lift t]
  | _, _, _, _, _, ρ, ρ', .letpair v t => by
    simp only [Cmp.ren, Ren.lift_comp', Val.ren_ren' ρ ρ' v, Cmp.ren_ren' ρ.lift.lift ρ'.lift.lift t]
  | _, _, _, _, _, ρ, ρ', .case v t u => by
    simp only [Cmp.ren, Ren.lift_comp', Val.ren_ren' ρ ρ' v, Cmp.ren_ren' ρ.lift ρ'.lift t, Cmp.ren_ren' ρ.lift ρ'.lift u]
  | _, _, _, _, _, ρ, ρ', .abort v => by
    simp only [Cmp.ren, Val.ren_ren' ρ ρ' v]
  | _, _, _, _, _, _, _, .stoup => rfl
  | _, _, _, _, _, ρ, ρ', .lapp v t => by
    simp only [Cmp.ren, Val.ren_ren' ρ ρ' v, Cmp.ren_ren' ρ ρ' t]
  | _, _, _, _, _, ρ, ρ', .slet t u => by
    simp only [Cmp.ren, Cmp.ren_ren' ρ ρ' t, Cmp.ren_ren' ρ ρ' u]
  | _, _, _, _, _, _, _, .star => rfl
  | _, _, _, _, _, ρ, ρ', .letstar t u => by
    simp only [Cmp.ren, Cmp.ren_ren' ρ ρ' t, Cmp.ren_ren' ρ ρ' u]
  | _, _, _, _, _, ρ, ρ', .tens v t => by
    simp only [Cmp.ren, Val.ren_ren' ρ ρ' v, Cmp.ren_ren' ρ ρ' t]
  | _, _, _, _, _, ρ, ρ', .lettens t u => by
    simp only [Cmp.ren, Ren.lift_comp', Cmp.ren_ren' ρ ρ' t, Cmp.ren_ren' ρ.lift ρ'.lift u]
  | _, _, _, _, _, ρ, ρ', .lam t => by
    simp only [Cmp.ren, Ren.lift_comp', Cmp.ren_ren' ρ.lift ρ'.lift t]
  | _, _, _, _, _, ρ, ρ', .app t v => by
    simp only [Cmp.ren, Cmp.ren_ren' ρ ρ' t, Val.ren_ren' ρ ρ' v]
  | _, _, _, _, _, ρ, ρ', .pair t u => by
    simp only [Cmp.ren, Cmp.ren_ren' ρ ρ' t, Cmp.ren_ren' ρ ρ' u]
  | _, _, _, _, _, ρ, ρ', .fst t => by
    simp only [Cmp.ren, Cmp.ren_ren' ρ ρ' t]
  | _, _, _, _, _, ρ, ρ', .snd t => by
    simp only [Cmp.ren, Cmp.ren_ren' ρ ρ' t]
  | _, _, _, _, _, _, _, .top => rfl
  | _, _, _, _, _, ρ, ρ', .inl t => by
    simp only [Cmp.ren, Cmp.ren_ren' ρ ρ' t]
  | _, _, _, _, _, ρ, ρ', .inr t => by
    simp only [Cmp.ren, Cmp.ren_ren' ρ ρ' t]
  | _, _, _, _, _, ρ, ρ', .match_ t u u' => by
    simp only [Cmp.ren, Cmp.ren_ren' ρ ρ' t, Cmp.ren_ren' ρ ρ' u, Cmp.ren_ren' ρ ρ' u']
  | _, _, _, _, _, ρ, ρ', .absurd t => by
    simp only [Cmp.ren, Cmp.ren_ren' ρ ρ' t]
  | _, _, _, _, _, ρ, ρ', .opd f v => by
    simp only [Cmp.ren, Val.ren_ren' ρ ρ' v]
  | _, _, _, _, _, ρ, ρ', .opl f v t => by
    simp only [Cmp.ren, Val.ren_ren' ρ ρ' v, Cmp.ren_ren' ρ ρ' t]
  | _, _, _, _, _, ρ, ρ', .iter s t => by
    simp only [Cmp.ren, Cmp.ren_ren' ρ ρ' s, Cmp.ren_ren' ρ ρ' t]
  | _, _, _, _, _, ρ, ρ', .fix s t => by
    simp only [Cmp.ren, Cmp.ren_ren' ρ ρ' s, Cmp.ren_ren' ρ ρ' t]
end

private theorem Ren.comp_wk {Γ Γ' : Ctx S} {A : VTy S.Base} (ρ : Ren Γ Γ') :
    ρ.comp (Ren.wk (A := A)) = Ren.wk.comp ρ.lift := rfl

end EEC

open EEC (ofTy ofCtx ofLTy ofCTy)

@[local simp]
theorem Ren.proof_emb_var {Γ Δ : Ctx S} {A : S.Ty} (ρ : Ren Γ Δ) (x : Var Γ A) :
    ρ.emb x.emb = (ρ x).emb := by
  induction x with
  | z => rfl
  | s x ih => exact ih (fun _ z => ρ (.s z))

theorem Ren.proof_emb_succ {Δ : Ctx S} {C : S.Ty} : {Γ : Ctx S} → (ρ : Ren Γ Δ) →
    {B : EEC.VTy S.Base} → (y : EEC.Var (ofCtx Γ) B) →
    Ren.emb (fun _ z => Var.s (B := C) (ρ z)) y = .s (ρ.emb y)
  | [], _, _, y => nomatch y
  | _ :: _, _, _, .z => rfl
  | _ :: _, ρ, _, .s y => Ren.proof_emb_succ (fun _ z => ρ (.s z)) y

@[local simp]
theorem Ren.proof_emb_lift {Γ Δ : Ctx S} {A : S.Ty} (ρ : Ren Γ Δ) :
    (ρ.lift (A := A)).emb = ρ.emb.lift := by
  funext B x
  cases x with
  | z => rfl
  | s y => exact Ren.proof_emb_succ ρ y

theorem Ren.proof_emb_id : (Γ : Ctx S) → {B : EEC.VTy S.Base} → (y : EEC.Var (ofCtx Γ) B) →
    (Ren.id Γ).emb y = y
  | [], _, y => nomatch y
  | _ :: _, _, .z => rfl
  | _ :: Γ, _, .s y => (Ren.proof_emb_succ (Ren.id Γ) y).trans (congrArg _ (Ren.proof_emb_id Γ y))

@[local simp]
theorem Ren.proof_emb_wk {Γ : Ctx S} {A : S.Ty} :
    (Ren.wk : Ren Γ (A :: Γ)).emb = EEC.Ren.wk := by
  funext B y
  exact (Ren.proof_emb_succ (Ren.id Γ) y).trans (congrArg _ (Ren.proof_emb_id Γ y))

namespace Tm

theorem proof_toValAux_ren {ε : Eff} {Γ Δ : Ctx S} {A : S.Ty} (ρ : Ren Γ Δ) (v : Tm S ε Γ A)
    (h : ε = .pure) : (v.ren ρ).toValAux h = (v.toValAux h).ren ρ.emb := by
  induction v generalizing Δ with
  | var x => simp [Tm.ren, toValAux, EEC.Val.ren]
  | pop p v ih => simp [Tm.ren, toValAux, EEC.Val.ren, ih]
  | eop f a => cases h
  | let_ v w ihv ihw => simp [Tm.ren, toValAux, EEC.Val.ren, ihv, ihw]
  | unit => simp [Tm.ren, toValAux, EEC.Val.ren]
  | pair v w ihv ihw => simp [Tm.ren, toValAux, EEC.Val.ren, ihv, ihw]
  | letpair v w ihv ihw => simp [Tm.ren, toValAux, EEC.Val.ren, ihv, ihw]
  | inl v ih => simp [Tm.ren, toValAux, EEC.Val.ren, ih]
  | inr v ih => simp [Tm.ren, toValAux, EEC.Val.ren, ih]
  | case v w₁ w₂ ihv ih₁ ih₂ => simp [Tm.ren, toValAux, EEC.Val.ren, ihv, ih₁, ih₂]
  | abort v ih => simp [Tm.ren, toValAux, EEC.Val.ren, ih]
  | iter a b => cases h

theorem proof_toVal_ren {Γ Δ : Ctx S} {A : S.Ty} (ρ : Ren Γ Δ) (v : Tm S .pure Γ A) :
    (v.ren ρ).toVal = v.toVal.ren ρ.emb :=
  proof_toValAux_ren ρ v rfl

theorem proof_E_ren {ε : Eff} {Γ Δ : Ctx S} {A : S.Ty} (ρ : Ren Γ Δ) (a : Tm S ε Γ A) :
    (a.ren ρ).E = a.E.ren ρ.emb := by
  induction a generalizing Δ with
  | var x => simp [Tm.ren, EEC.Cmp.ren, EEC.Val.ren]
  | pop p a ih => simp [Tm.ren, EEC.Cmp.ren, EEC.Val.ren, EEC.Ren.lift, ih]
  | eop f a ih => simp [Tm.ren, EEC.Cmp.ren, EEC.Val.ren, EEC.Ren.lift, ih]
  | let_ a b iha ihb => simp [Tm.ren, EEC.Cmp.ren, iha, ihb]
  | unit => simp [Tm.ren, EEC.Cmp.ren, EEC.Val.ren]
  | pair a b iha ihb =>
    simp [Tm.ren, EEC.Cmp.ren, EEC.Val.ren, EEC.Ren.lift, iha, ihb, EEC.Cmp.ren_ren',
      EEC.Ren.comp_wk]
  | letpair a c iha ihc =>
    simp [Tm.ren, EEC.Cmp.ren, EEC.Val.ren, EEC.Ren.lift, iha, ihc, EEC.Cmp.ren_ren',
      EEC.Ren.lift_comp', EEC.Ren.comp_wk]
  | inl a ih => simp [Tm.ren, EEC.Cmp.ren, EEC.Val.ren, EEC.Ren.lift, ih]
  | inr a ih => simp [Tm.ren, EEC.Cmp.ren, EEC.Val.ren, EEC.Ren.lift, ih]
  | case a b c iha ihb ihc =>
    simp [Tm.ren, EEC.Cmp.ren, EEC.Val.ren, EEC.Ren.lift, iha, ihb, ihc, EEC.Cmp.ren_ren',
      EEC.Ren.lift_comp', EEC.Ren.comp_wk]
  | abort a ih => simp [Tm.ren, EEC.Cmp.ren, EEC.Val.ren, EEC.Ren.lift, ih]
  | iter a b iha ihb => simp [Tm.ren, EEC.Cmp.ren, EEC.Val.ren, EEC.Ren.lift, iha, ihb]

end Tm

theorem LTm.proof_toCmp_ren {Γ Δ : Ctx S} {L : S.LTy} {P : S.CTy} (ρ : Ren Γ Δ) (u : LTm S Γ L P) :
    (u.ren ρ).toCmp = u.toCmp.ren ρ.emb := by
  induction u generalizing Δ with
  | stoup => simp [LTm.ren, EEC.Cmp.ren]
  | fst t ih => simp [LTm.ren, EEC.Cmp.ren, ih]
  | snd t ih => simp [LTm.ren, EEC.Cmp.ren, ih]
  | pair t s iht ihs => simp [LTm.ren, EEC.Cmp.ren, iht, ihs]
  | top => simp [LTm.ren, EEC.Cmp.ren]
  | lam r ih => simp [LTm.ren, EEC.Cmp.ren, ih]
  | fix s t ihs iht => simp [LTm.ren, EEC.Cmp.ren, ihs, iht]
  | app t v ih => simp [LTm.ren, EEC.Cmp.ren, ih, Tm.proof_toVal_ren]
  | let_ v r ih => simp [LTm.ren, EEC.Cmp.ren, ih, Tm.proof_toVal_ren]
  | op f v r ih => simp [LTm.ren, EEC.Cmp.ren, ih, Tm.proof_toVal_ren]
  | letpair v r ih => simp [LTm.ren, EEC.Cmp.ren, ih, Tm.proof_toVal_ren]
  | case v r₁ r₂ ih₁ ih₂ => simp [LTm.ren, EEC.Cmp.ren, ih₁, ih₂, Tm.proof_toVal_ren]
  | abort v => simp [LTm.ren, EEC.Cmp.ren, Tm.proof_toVal_ren]
  | slet t u iht ihu => simp [LTm.ren, EEC.Cmp.ren, iht, ihu]

@[local simp]
theorem Subst.proof_emb_var {Γ Δ : Ctx S} {A : S.Ty} (σ : Subst Γ Δ) (x : Var Γ A) :
    σ.emb x.emb = (σ x).toVal := by
  induction x with
  | z => rfl
  | s x ih => exact ih (fun _ z => σ (.s z))

theorem Subst.proof_emb_succ {Δ : Ctx S} {C : S.Ty} : {Γ : Ctx S} → (σ : Subst Γ Δ) →
    {B : EEC.VTy S.Base} → (y : EEC.Var (ofCtx Γ) B) →
    Subst.emb (fun _ z => (σ z).wk (B := C)) y = (σ.emb y).wk
  | [], _, _, y => nomatch y
  | _ :: _, σ, _, .z => (Tm.proof_toVal_ren Ren.wk (σ .z)).trans (by rw [Ren.proof_emb_wk]; rfl)
  | _ :: _, σ, _, .s y => Subst.proof_emb_succ (fun _ z => σ (.s z)) y

@[local simp]
theorem Subst.proof_emb_lift {Γ Δ : Ctx S} {A : S.Ty} (σ : Subst Γ Δ) :
    (σ.lift (A := A)).emb = σ.emb.lift := by
  funext B x
  cases x with
  | z => rfl
  | s y => exact Subst.proof_emb_succ σ y

theorem Subst.proof_emb_id_apply : (Γ : Ctx S) → {B : EEC.VTy S.Base} → (y : EEC.Var (ofCtx Γ) B) →
    (Subst.id Γ).emb y = .var y
  | [], _, y => nomatch y
  | _ :: _, _, .z => rfl
  | _ :: Γ, _, .s y =>
    (Subst.proof_emb_succ (Subst.id Γ) y).trans (by rw [Subst.proof_emb_id_apply Γ y]; rfl)

@[local simp]
theorem Subst.proof_emb_id (Γ : Ctx S) : (Subst.id Γ).emb = EEC.Subst.id (ofCtx Γ) := by
  funext B y; exact Subst.proof_emb_id_apply Γ y

@[local simp]
theorem Subst.proof_emb_wk {Γ : Ctx S} {A : S.Ty} :
    (Subst.wk : Subst Γ (A :: Γ)).emb = EEC.Subst.wk := by
  funext B y
  exact (Subst.proof_emb_succ (Subst.id Γ) y).trans (by rw [Subst.proof_emb_id_apply Γ y]; rfl)

@[local simp]
theorem Subst.proof_emb_cons {Γ Δ : Ctx S} {A : S.Ty} (σ : Subst Γ Δ) (v : Tm S .pure Δ A) :
    (σ.cons v).emb = σ.emb.cons v.toVal := by
  funext B x; cases x <;> rfl

namespace Tm

theorem proof_toValAux_subst {ε : Eff} {Γ Δ : Ctx S} {A : S.Ty} (σ : Subst Γ Δ) (v : Tm S ε Γ A)
    (h : ε = .pure) : (v.subst σ).toValAux h = (v.toValAux h).subst σ.emb := by
  induction v generalizing Δ with
  | var x =>
    cases h
    simp only [Tm.subst, Tm.up_pure, toValAux, EEC.Val.subst]
    exact (Subst.proof_emb_var σ x).symm
  | pop p v ih => simp [Tm.subst, toValAux, EEC.Val.subst, ih]
  | eop f a => cases h
  | let_ v w ihv ihw => simp [Tm.subst, toValAux, EEC.Val.subst, ihv, ihw]
  | unit => simp [Tm.subst, toValAux, EEC.Val.subst]
  | pair v w ihv ihw => simp [Tm.subst, toValAux, EEC.Val.subst, ihv, ihw]
  | letpair v w ihv ihw => simp [Tm.subst, toValAux, EEC.Val.subst, ihv, ihw]
  | inl v ih => simp [Tm.subst, toValAux, EEC.Val.subst, ih]
  | inr v ih => simp [Tm.subst, toValAux, EEC.Val.subst, ih]
  | case v w₁ w₂ ihv ih₁ ih₂ => simp [Tm.subst, toValAux, EEC.Val.subst, ihv, ih₁, ih₂]
  | abort v ih => simp [Tm.subst, toValAux, EEC.Val.subst, ih]
  | iter a b => cases h

theorem proof_toVal_subst {Γ Δ : Ctx S} {A : S.Ty} (σ : Subst Γ Δ) (v : Tm S .pure Γ A) :
    (v.subst σ).toVal = v.toVal.subst σ.emb :=
  proof_toValAux_subst σ v rfl

end Tm

namespace LTm

theorem proof_toCmp_subst {Γ Δ : Ctx S} {L : S.LTy} {P : S.CTy} (σ : Subst Γ Δ) (u : LTm S Γ L P) :
    (u.subst σ).toCmp = u.toCmp.subst σ.emb := by
  induction u generalizing Δ with
  | stoup => simp [LTm.subst, EEC.Cmp.subst]
  | fst t ih => simp [LTm.subst, EEC.Cmp.subst, ih]
  | snd t ih => simp [LTm.subst, EEC.Cmp.subst, ih]
  | pair t s iht ihs => simp [LTm.subst, EEC.Cmp.subst, iht, ihs]
  | top => simp [LTm.subst, EEC.Cmp.subst]
  | lam r ih => simp [LTm.subst, EEC.Cmp.subst, ih]
  | fix s t ihs iht => simp [LTm.subst, EEC.Cmp.subst, ihs, iht]
  | app t v ih => simp [LTm.subst, EEC.Cmp.subst, ih, Tm.proof_toVal_subst]
  | let_ v r ih => simp [LTm.subst, EEC.Cmp.subst, ih, Tm.proof_toVal_subst]
  | op f v r ih => simp [LTm.subst, EEC.Cmp.subst, ih, Tm.proof_toVal_subst]
  | letpair v r ih => simp [LTm.subst, EEC.Cmp.subst, ih, Tm.proof_toVal_subst]
  | case v r₁ r₂ ih₁ ih₂ => simp [LTm.subst, EEC.Cmp.subst, ih₁, ih₂, Tm.proof_toVal_subst]
  | abort v => simp [LTm.subst, EEC.Cmp.subst, Tm.proof_toVal_subst]
  | slet t u iht ihu => simp [LTm.subst, EEC.Cmp.subst, iht, ihu]

theorem proof_toCmp_ssubst {Γ : Ctx S} {L : S.LTy} {P : S.CTy} (u : LTm S Γ L P) :
    ∀ {L₀ : S.LTy} (θ : Lbl S Γ L₀ L), (u.ssubst θ).toCmp = u.toCmp.ssubst θ.toCmp := by
  induction u with
  | stoup => intro L₀ θ; simp [LTm.ssubst, EEC.Cmp.ssubst]
  | fst t ih => intro L₀ θ; simp [LTm.ssubst, EEC.Cmp.ssubst, ih]
  | snd t ih => intro L₀ θ; simp [LTm.ssubst, EEC.Cmp.ssubst, ih]
  | pair t s iht ihs => intro L₀ θ; simp [LTm.ssubst, EEC.Cmp.ssubst, iht, ihs]
  | top => intro L₀ θ; simp [LTm.ssubst, EEC.Cmp.ssubst]
  | lam r ih => intro L₀ θ; simp [LTm.ssubst, EEC.Cmp.ssubst, ih, proof_toCmp_ren]
  | fix s t ihs iht => intro L₀ θ; simp [LTm.ssubst, EEC.Cmp.ssubst, ihs]
  | app t v ih => intro L₀ θ; simp [LTm.ssubst, EEC.Cmp.ssubst, ih]
  | let_ v r ih => intro L₀ θ; simp [LTm.ssubst, EEC.Cmp.ssubst, ih, proof_toCmp_ren]
  | op f v r ih => intro L₀ θ; simp [LTm.ssubst, EEC.Cmp.ssubst, ih, proof_toCmp_ren]
  | letpair v r ih =>
    intro L₀ θ; simp [LTm.ssubst, EEC.Cmp.ssubst, ih, proof_toCmp_ren, EEC.Cmp.ren_ren']
  | case v r₁ r₂ ih₁ ih₂ => intro L₀ θ; simp [LTm.ssubst, EEC.Cmp.ssubst, ih₁, ih₂, proof_toCmp_ren]
  | abort v => intro L₀ θ; simp [LTm.ssubst, EEC.Cmp.ssubst]
  | slet t u iht ihu => intro L₀ θ; simp [LTm.ssubst, EEC.Cmp.ssubst, iht]

end LTm

end SSA
