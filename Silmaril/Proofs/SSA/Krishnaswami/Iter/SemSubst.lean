module

public import Silmaril.SSA.Krishnaswami.Iter.Sem.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Iter/SemSubst.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe w v u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]

attribute [local simp] comp_lift_assoc comp_toUnit

namespace Interp

variable {S : Sig} {K : IndexedElgotFreyd.{w} V} (I : Interp S K)

@[reassoc (attr := simp)]
theorem proof_ren_var {Γ Δ : Ctx S} {A : S.Ty} (ρ : Ren Γ Δ) (x : Var Γ A) :
    I.ren ρ ≫ I.var x = I.var (ρ x) := by
  induction x with
  | z => simp [ren]
  | s x ih => simpa [ren] using ih (fun _ y => ρ (.s y))

theorem proof_ren_succ {Γ Δ : Ctx S} {B : S.Ty} (ρ : Ren Γ Δ) :
    I.ren (fun _ x => Var.s (B := B) (ρ x)) = fst _ _ ≫ I.ren ρ := by
  induction Γ with
  | nil => exact toUnit_unique _ _
  | cons A Γ ih =>
    simp only [ren]
    rw [ih (fun _ x => ρ (.s x))]
    apply CartesianMonoidalCategory.hom_ext <;> simp

@[local simp]
theorem proof_ren_lift {Γ Δ : Ctx S} {A : S.Ty} (ρ : Ren Γ Δ) :
    I.ren (ρ.lift (A := A)) = I.ren ρ ▷ I.ty A := by
  have h : (fun (B : S.Ty) (x : Var Γ B) => ρ.lift (A := A) (.s x)) = fun _ x => .s (ρ x) := rfl
  simp only [ren, h, proof_ren_succ]
  apply CartesianMonoidalCategory.hom_ext <;> simp [Ren.lift]

@[local simp]
theorem proof_ren_id (Γ : Ctx S) : I.ren (Ren.id Γ) = 𝟙 _ := by
  induction Γ with
  | nil => exact toUnit_unique _ _
  | cons A Γ ih =>
    have h : (fun (B : S.Ty) (x : Var Γ B) => Ren.id (A :: Γ) (.s x)) =
        fun _ x => .s (Ren.id Γ x) := rfl
    simp only [ren, h, proof_ren_succ, ih]
    apply CartesianMonoidalCategory.hom_ext <;> simp [Ren.id]

@[local simp]
theorem proof_ren_wk {Γ : Ctx S} {A : S.Ty} : I.ren (Ren.wk : Ren Γ (A :: Γ)) = fst _ _ := by
  exact (I.proof_ren_succ (B := A) (Ren.id Γ)).trans (by simp)

@[local simp]
theorem proof_ren_wk_wk {Γ : Ctx S} {A B : S.Ty} :
    I.ren (Ren.wk.comp Ren.wk : Ren Γ (A :: B :: Γ)) = fst _ _ ≫ fst _ _ := by
  exact (I.proof_ren_succ (B := A) (Ren.wk : Ren Γ (B :: Γ))).trans (by simp)

@[local simp]
theorem proof_ren_comp {Γ Δ Θ : Ctx S} (ρ : Ren Γ Δ) (ρ' : Ren Δ Θ) :
    I.ren (ρ.comp ρ') = I.ren ρ' ≫ I.ren ρ := by
  induction Γ with
  | nil => exact toUnit_unique _ _
  | cons A Γ ih =>
    have h : (fun (B : S.Ty) (x : Var Γ B) => ρ.comp ρ' (.s x)) =
        Ren.comp (fun _ x => ρ (.s x)) ρ' := rfl
    simp only [ren, h]
    rw [ih (fun _ x => ρ (.s x))]
    apply CartesianMonoidalCategory.hom_ext <;> simp [Ren.comp]

theorem proof_interpP_ren : {Γ Δ : Ctx S} → {A : S.Ty} → (ρ : Ren Γ Δ) → (v : Tm S .pure Γ A) →
    I.interpP (v.ren ρ) = I.ren ρ ≫ I.interpP v
  | _, _, _, ρ, .var x => by simp [Tm.ren, interpP]
  | _, _, _, ρ, .pop p v => by simp [Tm.ren, interpP, proof_interpP_ren ρ v]
  | _, _, _, ρ, .let_ v w => by
    simp [Tm.ren, interpP, proof_interpP_ren ρ v, proof_interpP_ren ρ.lift w]
  | _, _, _, ρ, .unit => by simp [Tm.ren, interpP]
  | _, _, _, ρ, .pair v w => by
    simp [Tm.ren, interpP, proof_interpP_ren ρ v, proof_interpP_ren ρ w]
  | _, _, _, ρ, .letpair v w => by
    simp [Tm.ren, interpP, proof_interpP_ren ρ v, proof_interpP_ren ρ.lift.lift w]
  | _, _, _, ρ, .inl v => by simp [Tm.ren, interpP, proof_interpP_ren ρ v]
  | _, _, _, ρ, .inr v => by simp [Tm.ren, interpP, proof_interpP_ren ρ v]
  | _, _, _, ρ, .case v w₁ w₂ => by
    simp [Tm.ren, interpP, proof_interpP_ren ρ v, proof_interpP_ren ρ.lift w₁, proof_interpP_ren ρ.lift w₂]
  | _, _, _, ρ, .abort v => by
    simp [Tm.ren, interpP, proof_interpP_ren ρ v]
    exact (Distributive.lift_abort _ _).symm

theorem proof_interp_ren {ε : Eff} {Γ Δ : Ctx S} {A : S.Ty} (ρ : Ren Γ Δ) (a : Tm S ε Γ A) :
    I.interp (a.ren ρ) = K.reidx (I.ren ρ) (I.interp a) := by
  induction a generalizing Δ with
  | var x => simp [Tm.ren, interp]
  | pop p a ih => simp [Tm.ren, interp, K.reidx_bind, ih]
  | eop f a ih => simp [Tm.ren, interp, K.reidx_bind, ih]
  | let_ a b iha ihb => simp [Tm.ren, interp, K.reidx_bind, iha, ihb]
  | unit => simp [Tm.ren, interp]
  | pair a b iha ihb => simp [Tm.ren, interp, K.reidx_bind, iha, ihb]
  | letpair a c iha ihc => simp [Tm.ren, interp, K.reidx_bind, iha, ihc]
  | inl a ih => simp [Tm.ren, interp, K.reidx_bind, ih]
  | inr a ih => simp [Tm.ren, interp, K.reidx_bind, ih]
  | case a b c iha ihb ihc => simp [Tm.ren, interp, K.reidx_bind, iha, ihb, ihc]
  | abort a ih =>
    simp [Tm.ren, interp, K.reidx_bind, ih]
  | iter a b iha ihb => simp [Tm.ren, interp, K.reidx_bind, iha, ihb]

theorem proof_interp_up : {ε : Eff} → {Γ : Ctx S} → {A : S.Ty} → (v : Tm S .pure Γ A) →
    I.interp (v.up : Tm S ε Γ A) = K.pure (I.interpP v)
  | _, _, _, .var x => by simp [Tm.up, interp, interpP]
  | _, _, _, .pop p v => by simp [Tm.up, interp, interpP, proof_interp_up v]
  | _, _, _, .let_ v w => by simp [Tm.up, interp, interpP, proof_interp_up v, proof_interp_up w]
  | _, _, _, .unit => by simp [Tm.up, interp, interpP]
  | _, _, _, .pair v w => by simp [Tm.up, interp, interpP, proof_interp_up v, proof_interp_up w]
  | _, _, _, .letpair v w => by simp [Tm.up, interp, interpP, proof_interp_up v, proof_interp_up w]
  | _, _, _, .inl v => by simp [Tm.up, interp, interpP, proof_interp_up v]
  | _, _, _, .inr v => by simp [Tm.up, interp, interpP, proof_interp_up v]
  | _, _, _, .case v w₁ w₂ => by
    simp [Tm.up, interp, interpP, proof_interp_up v, proof_interp_up w₁, proof_interp_up w₂, K.case_pure]
  | _, _, _, .abort v => by simp [Tm.up, interp, interpP, proof_interp_up v, K.abort_eq_pure]

@[reassoc (attr := simp)]
theorem proof_subst_var {Γ Δ : Ctx S} {A : S.Ty} (σ : Subst Γ Δ) (x : Var Γ A) :
    I.subst σ ≫ I.var x = I.interpP (σ x) := by
  induction x with
  | z => simp [subst]
  | s x ih => simpa [subst] using ih (fun _ y => σ (.s y))

theorem proof_subst_succ {Γ Δ : Ctx S} {B : S.Ty} (σ : Subst Γ Δ) :
    I.subst (fun _ x => (σ x).wk (B := B)) = fst _ _ ≫ I.subst σ := by
  induction Γ with
  | nil => exact toUnit_unique _ _
  | cons A Γ ih =>
    simp only [subst]
    rw [ih (fun _ x => σ (.s x))]
    apply CartesianMonoidalCategory.hom_ext <;> simp [proof_interpP_ren]

@[local simp]
theorem proof_subst_lift {Γ Δ : Ctx S} {A : S.Ty} (σ : Subst Γ Δ) :
    I.subst (σ.lift (A := A)) = I.subst σ ▷ I.ty A := by
  have h : (fun (B : S.Ty) (x : Var Γ B) => σ.lift (A := A) (.s x)) = fun _ x => (σ x).wk := rfl
  simp only [subst, h, proof_subst_succ]
  apply CartesianMonoidalCategory.hom_ext <;> simp [Subst.lift, interpP]

@[local simp]
theorem proof_subst_id (Γ : Ctx S) : I.subst (Subst.id Γ) = 𝟙 _ := by
  induction Γ with
  | nil => exact toUnit_unique _ _
  | cons A Γ ih =>
    have h : (fun (B : S.Ty) (x : Var Γ B) => Subst.id (A :: Γ) (.s x)) =
        fun _ x => (Subst.id Γ x).wk := rfl
    simp only [subst, h, proof_subst_succ, ih]
    apply CartesianMonoidalCategory.hom_ext <;> simp [Subst.id, interpP]

@[local simp]
theorem proof_subst_wk {Γ : Ctx S} {A : S.Ty} : I.subst (Subst.wk : Subst Γ (A :: Γ)) = fst _ _ := by
  exact (I.proof_subst_succ (B := A) (Subst.id Γ)).trans (by simp)

@[local simp]
theorem proof_subst_cons {Γ Δ : Ctx S} {A : S.Ty} (σ : Subst Γ Δ) (v : Tm S .pure Δ A) :
    I.subst (σ.cons v) = lift (I.subst σ) (I.interpP v) := rfl

@[local simp]
theorem proof_subst_wk₂ {Γ : Ctx S} {A B : S.Ty} :
    I.subst (Subst.wk₂ : Subst Γ (B :: A :: Γ)) = fst _ _ ≫ fst _ _ := by
  exact (I.proof_subst_succ (B := B) (Subst.wk : Subst Γ (A :: Γ))).trans (by simp)

@[local simp]
theorem proof_subst_pair {Γ : Ctx S} {A B : S.Ty} :
    I.subst (Subst.pair : Subst (.prod A B :: Γ) (B :: A :: Γ)) =
      lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd _ _)) := by
  simp [Subst.pair, interpP]

theorem proof_interpP_subst : {Γ Δ : Ctx S} → {A : S.Ty} → (σ : Subst Γ Δ) → (v : Tm S .pure Γ A) →
    I.interpP (v.subst σ) = I.subst σ ≫ I.interpP v
  | _, _, _, σ, .var x => by simp [Tm.subst, interpP]
  | _, _, _, σ, .pop p v => by simp [Tm.subst, interpP, proof_interpP_subst σ v]
  | _, _, _, σ, .let_ v w => by
    simp [Tm.subst, interpP, proof_interpP_subst σ v, proof_interpP_subst σ.lift w]
  | _, _, _, σ, .unit => by simp [Tm.subst, interpP]
  | _, _, _, σ, .pair v w => by
    simp [Tm.subst, interpP, proof_interpP_subst σ v, proof_interpP_subst σ w]
  | _, _, _, σ, .letpair v w => by
    simp [Tm.subst, interpP, proof_interpP_subst σ v, proof_interpP_subst σ.lift.lift w]
  | _, _, _, σ, .inl v => by simp [Tm.subst, interpP, proof_interpP_subst σ v]
  | _, _, _, σ, .inr v => by simp [Tm.subst, interpP, proof_interpP_subst σ v]
  | _, _, _, σ, .case v w₁ w₂ => by
    simp [Tm.subst, interpP, proof_interpP_subst σ v, proof_interpP_subst σ.lift w₁, proof_interpP_subst σ.lift w₂]
  | _, _, _, σ, .abort v => by
    simp [Tm.subst, interpP, proof_interpP_subst σ v]
    exact (Distributive.lift_abort _ _).symm

theorem proof_interp_subst {ε : Eff} {Γ Δ : Ctx S} {A : S.Ty} (σ : Subst Γ Δ) (a : Tm S ε Γ A) :
    I.interp (a.subst σ) = K.reidx (I.subst σ) (I.interp a) := by
  induction a generalizing Δ with
  | var x => simp [Tm.subst, interp, proof_interp_up]
  | pop p a ih => simp [Tm.subst, interp, K.reidx_bind, ih]
  | eop f a ih => simp [Tm.subst, interp, K.reidx_bind, ih]
  | let_ a b iha ihb => simp [Tm.subst, interp, K.reidx_bind, iha, ihb]
  | unit => simp [Tm.subst, interp]
  | pair a b iha ihb => simp [Tm.subst, interp, K.reidx_bind, iha, ihb]
  | letpair a c iha ihc => simp [Tm.subst, interp, K.reidx_bind, iha, ihc]
  | inl a ih => simp [Tm.subst, interp, K.reidx_bind, ih]
  | inr a ih => simp [Tm.subst, interp, K.reidx_bind, ih]
  | case a b c iha ihb ihc =>
    simp [Tm.subst, interp, K.reidx_bind, iha, ihb, ihc]
  | abort a ih =>
    simp [Tm.subst, interp, K.reidx_bind, ih]
  | iter a b iha ihb => simp [Tm.subst, interp, K.reidx_bind, iha, ihb]

end Interp

end SSA
