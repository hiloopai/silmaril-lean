module

public import Silmaril.SSA.Krishnaswami.EEC.Sem.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/EEC/SemSubst.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe v u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]

attribute [local simp] comp_lift_assoc comp_toUnit comp_toUnit_assoc


namespace EEC

namespace Interp

variable {S : Sig} {M : ElgotModel V} (I : Interp S M)

@[reassoc (attr := simp)]
theorem proof_ren_var {Γ Γ' : Ctx S} {A : VTy S.Base} (ρ : Ren Γ Γ') (x : Var Γ A) :
    I.ren ρ ≫ I.var x = I.var (ρ x) := by
  induction x with
  | z => simp [ren]
  | s x ih => simpa [ren] using ih (fun _ y => ρ (.s y))

theorem proof_ren_succ {Γ Γ' : Ctx S} {B : VTy S.Base} (ρ : Ren Γ Γ') :
    I.ren (fun _ x => Var.s (B := B) (ρ x)) = fst _ _ ≫ I.ren ρ := by
  induction Γ with
  | nil => exact toUnit_unique _ _
  | cons A Γ ih =>
    simp only [ren]
    rw [ih (fun _ x => ρ (.s x))]
    apply CartesianMonoidalCategory.hom_ext <;> simp

@[local simp]
theorem proof_ren_lift {Γ Γ' : Ctx S} {A : VTy S.Base} (ρ : Ren Γ Γ') :
    I.ren (ρ.lift (A := A)) = I.ren ρ ▷ I.vt A := by
  have h : (fun (B : VTy S.Base) (x : Var Γ B) => ρ.lift (A := A) (.s x)) =
      fun _ x => .s (ρ x) := rfl
  simp only [ren, h, proof_ren_succ]
  apply CartesianMonoidalCategory.hom_ext <;> simp [Ren.lift]

@[local simp]
theorem proof_ren_id (Γ : Ctx S) : I.ren (Ren.id Γ) = 𝟙 _ := by
  induction Γ with
  | nil => exact toUnit_unique _ _
  | cons A Γ ih =>
    have h : (fun (B : VTy S.Base) (x : Var Γ B) => Ren.id (A :: Γ) (.s x)) =
        fun _ x => .s (Ren.id Γ x) := rfl
    simp only [ren, h, proof_ren_succ, ih]
    apply CartesianMonoidalCategory.hom_ext <;> simp [Ren.id]

@[local simp]
theorem proof_ren_wk {Γ : Ctx S} {A : VTy S.Base} : I.ren (Ren.wk : Ren Γ (A :: Γ)) = fst _ _ := by
  exact (I.proof_ren_succ (B := A) (Ren.id Γ)).trans (by simp)

@[local simp]
theorem proof_ren_wk_wk {Γ : Ctx S} {A B : VTy S.Base} :
    I.ren (Ren.wk.comp Ren.wk : Ren Γ (A :: B :: Γ)) = fst _ _ ≫ fst _ _ := by
  exact (I.proof_ren_succ (B := A) (Ren.wk : Ren Γ (B :: Γ))).trans (by simp)

mutual
theorem proof_interpV_ren : {Γ Γ' : Ctx S} → {A : VTy S.Base} → (ρ : Ren Γ Γ') → (v : Val S Γ A) →
    I.interpV (v.ren ρ) = I.ren ρ ≫ I.interpV v
  | _, _, _, ρ, .var x => by
    simp [Val.ren, interpV]
  | _, _, _, ρ, .unit => by
    simp [Val.ren, interpV]
  | _, _, _, ρ, .pair v w => by
    simp [Val.ren, interpV, proof_interpV_ren ρ v, proof_interpV_ren ρ w]
  | _, _, _, ρ, .pop p v => by
    simp [Val.ren, interpV, proof_interpV_ren ρ v]
  | _, _, _, ρ, .inl v => by
    simp [Val.ren, interpV, proof_interpV_ren ρ v]
  | _, _, _, ρ, .inr v => by
    simp [Val.ren, interpV, proof_interpV_ren ρ v]
  | _, _, _, ρ, .llam t => by
    simp [Val.ren, interpV, proof_interpC_ren ρ t]
  | _, _, _, ρ, .let_ v w => by
    simp [Val.ren, interpV, proof_interpV_ren ρ v, proof_interpV_ren ρ.lift w]
  | _, _, _, ρ, .letpair v w => by
    simp [Val.ren, interpV, proof_interpV_ren ρ v, proof_interpV_ren ρ.lift.lift w]
  | _, _, _, ρ, .case v w₁ w₂ => by
    simp [Val.ren, interpV, proof_interpV_ren ρ v, proof_interpV_ren ρ.lift w₁, proof_interpV_ren ρ.lift w₂]
  | _, _, _, ρ, .abort v => by
    simp [Val.ren, interpV, proof_interpV_ren ρ v]
    exact (Distributive.lift_abort _ _).symm
theorem proof_interpC_ren : {Γ Γ' : Ctx S} → {Δ : Stoup S} → {P : CTy S.Base} → (ρ : Ren Γ Γ') →
    (t : Cmp S Γ Δ P) → I.interpC (t.ren ρ) = I.ren ρ ≫ I.interpC t
  | _, _, _, _, ρ, .let_ v t => by
    simp [Cmp.ren, interpC, proof_interpV_ren ρ v, proof_interpC_ren ρ.lift t]
  | _, _, _, _, ρ, .letpair v t => by
    simp [Cmp.ren, interpC, proof_interpV_ren ρ v, proof_interpC_ren ρ.lift.lift t]
  | _, _, _, _, ρ, .case v t₁ t₂ => by
    simp [Cmp.ren, interpC, proof_interpV_ren ρ v, proof_interpC_ren ρ.lift t₁, proof_interpC_ren ρ.lift t₂]
  | _, _, _, _, ρ, .abort v => by
    simp [Cmp.ren, interpC, proof_interpV_ren ρ v]
    exact (Distributive.lift_abort _ _).symm
  | _, _, _, _, ρ, .stoup => by
    simp [Cmp.ren, interpC]
  | _, _, _, _, ρ, .lapp v t => by
    simp [Cmp.ren, interpC, M.reidx_comp, proof_interpV_ren ρ v, proof_interpC_ren ρ t]
  | _, _, _, _, ρ, .slet t u => by
    simp [Cmp.ren, interpC, M.reidx_comp, proof_interpC_ren ρ t, proof_interpC_ren ρ u]
  | _, _, _, _, ρ, .star => by
    simp [Cmp.ren, interpC]
  | _, _, _, _, ρ, .letstar t u => by
    simp [Cmp.ren, interpC, M.reidx_comp, proof_interpC_ren ρ t, proof_interpC_ren ρ u]
  | _, _, _, _, ρ, .tens v t => by
    simp [Cmp.ren, interpC, M.reidx_comp, proof_interpV_ren ρ v, proof_interpC_ren ρ t]
  | _, _, _, _, ρ, .lettens t u => by
    simp [Cmp.ren, interpC, M.reidx_comp, M.reidx_cocur, proof_interpC_ren ρ t, proof_interpC_ren ρ.lift u]
  | _, _, _, _, ρ, .lam t => by
    simp [Cmp.ren, interpC, M.reidx_cur, proof_interpC_ren ρ.lift t]
  | _, _, _, _, ρ, .app t v => by
    simp [Cmp.ren, interpC, M.reidx_comp, proof_interpV_ren ρ v, proof_interpC_ren ρ t]
  | _, _, _, _, ρ, .pair t u => by
    simp [Cmp.ren, interpC, M.reidx_pair, proof_interpC_ren ρ t, proof_interpC_ren ρ u]
  | _, _, _, _, ρ, .fst t => by
    simp [Cmp.ren, interpC, M.reidx_comp, proof_interpC_ren ρ t]
  | _, _, _, _, ρ, .snd t => by
    simp [Cmp.ren, interpC, M.reidx_comp, proof_interpC_ren ρ t]
  | _, _, _, _, ρ, .top => by
    simp [Cmp.ren, interpC]
  | _, _, _, _, ρ, .inl t => by
    simp [Cmp.ren, interpC, M.reidx_comp, proof_interpC_ren ρ t]
  | _, _, _, _, ρ, .inr t => by
    simp [Cmp.ren, interpC, M.reidx_comp, proof_interpC_ren ρ t]
  | _, _, _, _, ρ, .match_ t u₁ u₂ => by
    simp [Cmp.ren, interpC, M.reidx_comp, M.reidx_copair, proof_interpC_ren ρ t, proof_interpC_ren ρ u₁, proof_interpC_ren ρ u₂]
  | _, _, _, _, ρ, .absurd t => by
    simp [Cmp.ren, interpC, M.reidx_comp, proof_interpC_ren ρ t]
  | _, _, _, _, ρ, .opd f v => by
    simp [Cmp.ren, interpC, proof_interpV_ren ρ v]
  | _, _, _, _, ρ, .opl f v t => by
    simp [Cmp.ren, interpC, M.reidx_comp, proof_interpV_ren ρ v, proof_interpC_ren ρ t]
  | _, _, _, _, ρ, .iter s t => by
    simp [Cmp.ren, interpC, M.reidx_comp, I.reidx_it, proof_interpC_ren ρ s, proof_interpC_ren ρ t]
  | _, _, _, _, ρ, .fix s t => by
    simp [Cmp.ren, interpC, M.reidx_comp, I.reidx_fx, proof_interpC_ren ρ s, proof_interpC_ren ρ t]
end

@[reassoc (attr := simp)]
theorem proof_subst_var {Γ Γ' : Ctx S} {A : VTy S.Base} (σ : Subst Γ Γ') (x : Var Γ A) :
    I.subst σ ≫ I.var x = I.interpV (σ x) := by
  induction x with
  | z => simp [subst]
  | s x ih => simpa [subst] using ih (fun _ y => σ (.s y))

theorem proof_subst_succ {Γ Γ' : Ctx S} {B : VTy S.Base} (σ : Subst Γ Γ') :
    I.subst (fun _ x => (σ x).wk (B := B)) = fst _ _ ≫ I.subst σ := by
  induction Γ with
  | nil => exact toUnit_unique _ _
  | cons A Γ ih =>
    simp only [subst]
    rw [ih (fun _ x => σ (.s x))]
    apply CartesianMonoidalCategory.hom_ext <;> simp [proof_interpV_ren]

@[local simp]
theorem proof_subst_lift {Γ Γ' : Ctx S} {A : VTy S.Base} (σ : Subst Γ Γ') :
    I.subst (σ.lift (A := A)) = I.subst σ ▷ I.vt A := by
  have h : (fun (B : VTy S.Base) (x : Var Γ B) => σ.lift (A := A) (.s x)) =
      fun _ x => (σ x).wk := rfl
  simp only [subst, h, proof_subst_succ]
  apply CartesianMonoidalCategory.hom_ext <;> simp [Subst.lift, interpV]

@[local simp]
theorem proof_subst_id (Γ : Ctx S) : I.subst (Subst.id Γ) = 𝟙 _ := by
  induction Γ with
  | nil => exact toUnit_unique _ _
  | cons A Γ ih =>
    have h : (fun (B : VTy S.Base) (x : Var Γ B) => Subst.id (A :: Γ) (.s x)) =
        fun _ x => (Subst.id Γ x).wk := rfl
    simp only [subst, h, proof_subst_succ, ih]
    apply CartesianMonoidalCategory.hom_ext <;> simp [Subst.id, interpV]

@[local simp]
theorem proof_subst_wk {Γ : Ctx S} {A : VTy S.Base} :
    I.subst (Subst.wk : Subst Γ (A :: Γ)) = fst _ _ := by
  exact (I.proof_subst_succ (B := A) (Subst.id Γ)).trans (by simp)

@[local simp]
theorem proof_subst_cons {Γ Γ' : Ctx S} {A : VTy S.Base} (σ : Subst Γ Γ') (v : Val S Γ' A) :
    I.subst (σ.cons v) = lift (I.subst σ) (I.interpV v) := rfl

@[local simp]
theorem proof_subst_pair {Γ : Ctx S} {A B : VTy S.Base} :
    I.subst (Subst.pair : Subst (.prod A B :: Γ) (B :: A :: Γ)) =
      lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd _ _)) := by
  have e : I.subst (Subst.pair : Subst (.prod A B :: Γ) (B :: A :: Γ)) =
      lift (I.subst (fun _ x => ((Subst.wk (A := A) x).wk (B := B))))
        (I.interpV (.pair (.var (.s .z)) (.var .z))) := rfl
  rw [e, I.proof_subst_succ (B := B) (Subst.wk (A := A)), proof_subst_wk]
  simp [interpV]

mutual
theorem proof_interpV_subst : {Γ Γ' : Ctx S} → {A : VTy S.Base} → (σ : Subst Γ Γ') → (v : Val S Γ A) →
    I.interpV (v.subst σ) = I.subst σ ≫ I.interpV v
  | _, _, _, σ, .var x => by
    simp [Val.subst, interpV]
  | _, _, _, σ, .unit => by
    simp [Val.subst, interpV]
  | _, _, _, σ, .pair v w => by
    simp [Val.subst, interpV, proof_interpV_subst σ v, proof_interpV_subst σ w]
  | _, _, _, σ, .pop p v => by
    simp [Val.subst, interpV, proof_interpV_subst σ v]
  | _, _, _, σ, .inl v => by
    simp [Val.subst, interpV, proof_interpV_subst σ v]
  | _, _, _, σ, .inr v => by
    simp [Val.subst, interpV, proof_interpV_subst σ v]
  | _, _, _, σ, .llam t => by
    simp [Val.subst, interpV, proof_interpC_subst σ t]
  | _, _, _, σ, .let_ v w => by
    simp [Val.subst, interpV, proof_interpV_subst σ v, proof_interpV_subst σ.lift w]
  | _, _, _, σ, .letpair v w => by
    simp [Val.subst, interpV, proof_interpV_subst σ v, proof_interpV_subst σ.lift.lift w]
  | _, _, _, σ, .case v w₁ w₂ => by
    simp [Val.subst, interpV, proof_interpV_subst σ v, proof_interpV_subst σ.lift w₁, proof_interpV_subst σ.lift w₂]
  | _, _, _, σ, .abort v => by
    simp [Val.subst, interpV, proof_interpV_subst σ v]
    exact (Distributive.lift_abort _ _).symm
theorem proof_interpC_subst : {Γ Γ' : Ctx S} → {Δ : Stoup S} → {P : CTy S.Base} → (σ : Subst Γ Γ') →
    (t : Cmp S Γ Δ P) → I.interpC (t.subst σ) = I.subst σ ≫ I.interpC t
  | _, _, _, _, σ, .let_ v t => by
    simp [Cmp.subst, interpC, proof_interpV_subst σ v, proof_interpC_subst σ.lift t]
  | _, _, _, _, σ, .letpair v t => by
    simp [Cmp.subst, interpC, proof_interpV_subst σ v, proof_interpC_subst σ.lift.lift t]
  | _, _, _, _, σ, .case v t₁ t₂ => by
    simp [Cmp.subst, interpC, proof_interpV_subst σ v, proof_interpC_subst σ.lift t₁, proof_interpC_subst σ.lift t₂]
  | _, _, _, _, σ, .abort v => by
    simp [Cmp.subst, interpC, proof_interpV_subst σ v]
    exact (Distributive.lift_abort _ _).symm
  | _, _, _, _, σ, .stoup => by
    simp [Cmp.subst, interpC]
  | _, _, _, _, σ, .lapp v t => by
    simp [Cmp.subst, interpC, M.reidx_comp, proof_interpV_subst σ v, proof_interpC_subst σ t]
  | _, _, _, _, σ, .slet t u => by
    simp [Cmp.subst, interpC, M.reidx_comp, proof_interpC_subst σ t, proof_interpC_subst σ u]
  | _, _, _, _, σ, .star => by
    simp [Cmp.subst, interpC]
  | _, _, _, _, σ, .letstar t u => by
    simp [Cmp.subst, interpC, M.reidx_comp, proof_interpC_subst σ t, proof_interpC_subst σ u]
  | _, _, _, _, σ, .tens v t => by
    simp [Cmp.subst, interpC, M.reidx_comp, proof_interpV_subst σ v, proof_interpC_subst σ t]
  | _, _, _, _, σ, .lettens t u => by
    simp [Cmp.subst, interpC, M.reidx_comp, M.reidx_cocur, proof_interpC_subst σ t, proof_interpC_subst σ.lift u]
  | _, _, _, _, σ, .lam t => by
    simp [Cmp.subst, interpC, M.reidx_cur, proof_interpC_subst σ.lift t]
  | _, _, _, _, σ, .app t v => by
    simp [Cmp.subst, interpC, M.reidx_comp, proof_interpV_subst σ v, proof_interpC_subst σ t]
  | _, _, _, _, σ, .pair t u => by
    simp [Cmp.subst, interpC, M.reidx_pair, proof_interpC_subst σ t, proof_interpC_subst σ u]
  | _, _, _, _, σ, .fst t => by
    simp [Cmp.subst, interpC, M.reidx_comp, proof_interpC_subst σ t]
  | _, _, _, _, σ, .snd t => by
    simp [Cmp.subst, interpC, M.reidx_comp, proof_interpC_subst σ t]
  | _, _, _, _, σ, .top => by
    simp [Cmp.subst, interpC]
  | _, _, _, _, σ, .inl t => by
    simp [Cmp.subst, interpC, M.reidx_comp, proof_interpC_subst σ t]
  | _, _, _, _, σ, .inr t => by
    simp [Cmp.subst, interpC, M.reidx_comp, proof_interpC_subst σ t]
  | _, _, _, _, σ, .match_ t u₁ u₂ => by
    simp [Cmp.subst, interpC, M.reidx_comp, M.reidx_copair, proof_interpC_subst σ t, proof_interpC_subst σ u₁, proof_interpC_subst σ u₂]
  | _, _, _, _, σ, .absurd t => by
    simp [Cmp.subst, interpC, M.reidx_comp, proof_interpC_subst σ t]
  | _, _, _, _, σ, .opd f v => by
    simp [Cmp.subst, interpC, proof_interpV_subst σ v]
  | _, _, _, _, σ, .opl f v t => by
    simp [Cmp.subst, interpC, M.reidx_comp, proof_interpV_subst σ v, proof_interpC_subst σ t]
  | _, _, _, _, σ, .iter s t => by
    simp [Cmp.subst, interpC, M.reidx_comp, I.reidx_it, proof_interpC_subst σ s, proof_interpC_subst σ t]
  | _, _, _, _, σ, .fix s t => by
    simp [Cmp.subst, interpC, M.reidx_comp, I.reidx_fx, proof_interpC_subst σ s, proof_interpC_subst σ t]
end

theorem proof_interpC_ssubst : {Γ : Ctx S} → {Δ : Stoup S} → {P Q : CTy S.Base} →
    (u : Cmp S Γ (some P) Q) → (t : Cmp S Γ Δ P) →
    I.interpC (u.ssubst t) = M.comp (I.interpC t) (I.interpC u)
  | _, _, _, _, .let_ v u, t => by
    simp [Cmp.ssubst, interpC, proof_interpC_ssubst u t.wk, proof_interpC_ren, M.reidx_comp]
  | _, _, _, _, .letpair v u, t => by
    simp [Cmp.ssubst, interpC, proof_interpC_ssubst u (t.ren (Ren.wk.comp Ren.wk)), proof_interpC_ren,
      M.reidx_comp]
  | _, _, _, _, .case v u₁ u₂, t => by
    simp [Cmp.ssubst, interpC, proof_interpC_ssubst u₁ t.wk, proof_interpC_ssubst u₂ t.wk, proof_interpC_ren,
      M.comp_case, M.reidx_comp]
  | _, _, _, _, .abort v, t => Distributive.hom_ext_of_zero (I.interpV v) _ _
  | _, _, _, _, .stoup, t => by simp [Cmp.ssubst, interpC, M.comp_id]
  | _, _, _, _, .lapp v u, t => by simp [Cmp.ssubst, interpC, proof_interpC_ssubst u t, M.assoc]
  | _, _, _, _, .slet u u', t => by simp [Cmp.ssubst, interpC, proof_interpC_ssubst u t, M.assoc]
  | _, _, _, _, .letstar u u', t => by simp [Cmp.ssubst, interpC, proof_interpC_ssubst u t, M.assoc]
  | _, _, _, _, .tens v u, t => by simp [Cmp.ssubst, interpC, proof_interpC_ssubst u t, M.assoc]
  | _, _, _, _, .lettens u u', t => by simp [Cmp.ssubst, interpC, proof_interpC_ssubst u t, M.assoc]
  | _, _, _, _, .lam u, t => by
    simp [Cmp.ssubst, interpC, proof_interpC_ssubst u t.wk, proof_interpC_ren, M.comp_cur]
  | _, _, _, _, .app u v, t => by simp [Cmp.ssubst, interpC, proof_interpC_ssubst u t, M.assoc]
  | _, _, _, _, .pair u u', t => by
    simp [Cmp.ssubst, interpC, proof_interpC_ssubst u t, proof_interpC_ssubst u' t, M.comp_pair]
  | _, _, _, _, .fst u, t => by simp [Cmp.ssubst, interpC, proof_interpC_ssubst u t, M.assoc]
  | _, _, _, _, .snd u, t => by simp [Cmp.ssubst, interpC, proof_interpC_ssubst u t, M.assoc]
  | _, _, _, _, .top, t => M.top_ext _ _
  | _, _, _, _, .inl u, t => by simp [Cmp.ssubst, interpC, proof_interpC_ssubst u t, M.assoc]
  | _, _, _, _, .inr u, t => by simp [Cmp.ssubst, interpC, proof_interpC_ssubst u t, M.assoc]
  | _, _, _, _, .match_ u u₁ u₂, t => by
    simp [Cmp.ssubst, interpC, proof_interpC_ssubst u t, M.assoc]
  | _, _, _, _, .absurd u, t => by simp [Cmp.ssubst, interpC, proof_interpC_ssubst u t, M.assoc]
  | _, _, _, _, .opl f v u, t => by simp [Cmp.ssubst, interpC, proof_interpC_ssubst u t, M.assoc]
  | _, _, _, _, .iter s b, t => by simp [Cmp.ssubst, interpC, proof_interpC_ssubst s t, M.assoc]
  | _, _, _, _, .fix s b, t => by simp [Cmp.ssubst, interpC, proof_interpC_ssubst s t, M.assoc]

end Interp

end EEC

end SSA
