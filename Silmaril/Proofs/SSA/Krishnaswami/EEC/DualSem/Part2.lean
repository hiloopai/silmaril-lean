module

public import Silmaril.SSA.Krishnaswami.EEC.DualSem.Part1.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/EEC/DualSem.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe v u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]

namespace EEC

namespace Interp

variable {S : Sig} {M : ElgotModel V} (I : Interp S M)

theorem proof_ctx_dual : (Γ : Ctx S) → I.dual.ctx Γ = I.ctx (Ctx.dv Γ)
  | [] => rfl
  | A :: Γ => by
    show I.dual.ctx Γ ⊗ I.dual.vt A = I.ctx (Ctx.dv Γ) ⊗ I.vt A.dv
    rw [proof_ctx_dual Γ, vt_dual]

theorem proof_var_dual : {Γ : Ctx S} → {A : VTy S.Base} → (x : Var Γ A) →
    HEqV (I.dual.var x) (I.var x.dv)
  | _ :: Γ, _, .z => HEqV.snd (I.proof_ctx_dual Γ) (I.vt_dual _)
  | B :: Γ, _, .s x => HEqV.comp (HEqV.fst (I.proof_ctx_dual Γ) (I.vt_dual B)) (proof_var_dual x)

mutual
theorem proof_interpV_dual_heqV : {Γ : Ctx S} → {A : VTy S.Base} → (v : Val S Γ A) →
    HEqV (I.dual.interpV v) (I.interpV v.dv)
  | _, _, .var x => I.proof_var_dual x
  | Γ, _, .unit => HEqV.toUnit (I.proof_ctx_dual Γ)
  | _, _, .pair v w => HEqV.lift (proof_interpV_dual_heqV v) (proof_interpV_dual_heqV w)
  | _, _, .pop p v => by
    rw [Val.dv_pop, interpV_popAt]
    exact HEqV.comp (proof_interpV_dual_heqV v) ((I.dual_pop p).trans (I.popAt_heq p _ _).symm)
  | _, _, .inl (A := A) (B := B) v =>
    HEqV.comp (proof_interpV_dual_heqV v) (HEqV.inl (I.vt_dual A) (I.vt_dual B))
  | _, _, .inr (A := A) (B := B) v =>
    HEqV.comp (proof_interpV_dual_heqV v) (HEqV.inr (I.vt_dual A) (I.vt_dual B))
  | _, _, .llam t => (proof_interpC_dual_heqC t).toV
  | Γ, _, .let_ v w =>
    HEqV.comp (HEqV.lift (HEqV.id (I.proof_ctx_dual Γ)) (proof_interpV_dual_heqV v)) (proof_interpV_dual_heqV w)
  | Γ, _, .letpair (A := A) (B := B) v w =>
    HEqV.comp (HEqV.lift (HEqV.id (I.proof_ctx_dual Γ)) (proof_interpV_dual_heqV v))
      (HEqV.comp (HEqV.unpair (I.proof_ctx_dual Γ) (I.vt_dual A) (I.vt_dual B)) (proof_interpV_dual_heqV w))
  | Γ, _, .case (A := A) (B := B) v w₁ w₂ =>
    HEqV.comp (HEqV.lift (HEqV.id (I.proof_ctx_dual Γ)) (proof_interpV_dual_heqV v))
      (HEqV.case (I.proof_ctx_dual Γ) (I.vt_dual A) (I.vt_dual B) (proof_interpV_dual_heqV w₁)
        (proof_interpV_dual_heqV w₂))
  | Γ, C, .abort v =>
    HEqV.comp (HEqV.lift (HEqV.id (I.proof_ctx_dual Γ)) (proof_interpV_dual_heqV v))
      (HEqV.abort (I.proof_ctx_dual Γ) (I.vt_dual C))
theorem proof_interpC_dual_heqC : {Γ : Ctx S} → {Δ : Stoup S} → {Q : CTy S.Base} →
    (t : Cmp S Γ Δ Q) →
    M.HEqC (P := I.dual.ct Q) (Q := I.dual.stp Δ) (I.dual.interpC t) (I.interpC t.dc)
  | Γ, _, _, .let_ v t =>
    Model.HEqC.precomp (HEqV.lift (HEqV.id (I.proof_ctx_dual Γ)) (proof_interpV_dual_heqV v))
      (proof_interpC_dual_heqC t)
  | Γ, _, _, .letpair (A := A) (B := B) v t =>
    Model.HEqC.precomp (HEqV.lift (HEqV.id (I.proof_ctx_dual Γ)) (proof_interpV_dual_heqV v))
      (Model.HEqC.precomp (HEqV.unpair (I.proof_ctx_dual Γ) (I.vt_dual A) (I.vt_dual B))
        (proof_interpC_dual_heqC t))
  | Γ, _, _, .case (A := A) (B := B) v t₁ t₂ =>
    Model.HEqC.precomp (HEqV.lift (HEqV.id (I.proof_ctx_dual Γ)) (proof_interpV_dual_heqV v))
      (Model.HEqC.case (I.proof_ctx_dual Γ) (I.vt_dual A) (I.vt_dual B) (proof_interpC_dual_heqC t₁)
        (proof_interpC_dual_heqC t₂))
  | Γ, Δ, Q, .abort v =>
    Model.HEqC.precomp (HEqV.lift (HEqV.id (I.proof_ctx_dual Γ)) (proof_interpV_dual_heqV v))
      (Model.HEqC.abort (I.proof_ctx_dual Γ) (I.ct_dual Q) (I.stp_dual Δ))
  -- `z`: the identity on both sides
  | Γ, _, Q, .stoup => Model.HEqC.id (I.proof_ctx_dual Γ) (I.ct_dual Q)
  -- `v[t₁]`: `m⋆ = ⟦vᵛ⟧`, and `⟦vᵛ[k]⟧ = id ; ⟦vᵛ⟧`
  | _, _, _, .lapp (P := P) (Q := Q) v t => by
    rw [Cmp.dc_lapp, I.interpC_ssubst]
    simp only [interpC, M.id_comp]
    exact Model.HEqC.comp
      (Model.HEqC.ofV (proof_interpV_dual_heqV v) (I.ct_dual Q) (I.ct_dual P)) (proof_interpC_dual_heqC t)
  -- `let z = t₁; u`: `⟦uᶜ⟧ ; ⟦t₁ᶜ⟧` on both sides
  | _, _, _, .slet t u => Model.HEqC.comp (proof_interpC_dual_heqC u) (proof_interpC_dual_heqC t)
  -- `∗`: the identity on both sides
  | Γ, _, _, .star => Model.HEqC.id (I.proof_ctx_dual Γ) rfl
  -- `let ∗ = t₁; u`: `m⋆ = ⟦uᶜ⟧`
  | _, _, _, .letstar t u => by
    rw [Cmp.dc_letstar, I.interpC_ssubst]
    exact Model.HEqC.comp (proof_interpC_dual_heqC u) (proof_interpC_dual_heqC t)
  -- `F v ⊗ t₁`: `m⋆ = v*ev`, and `⟦k(vᵛ)⟧ = id ; v*ev`
  | _, _, _, .tens (A := A) (P := P) v t => by
    rw [Cmp.dc_tens, I.interpC_ssubst]
    simp only [interpC, M.id_comp]
    exact Model.HEqC.comp
      (Model.HEqC.precomp (proof_interpV_dual_heqV v) (Model.HEqC.ev (I.vt_dual A) (I.ct_dual P)))
      (proof_interpC_dual_heqC t)
  -- `let F x ⊗ z = t₁; u`: `m⋆ = cur(⟦uᶜ⟧) = ⟦λx. uᶜ⟧`
  | Γ, _, _, .lettens (A := A) t u => by
    rw [Cmp.dc_lettens, I.interpC_ssubst]
    simp only [interpC]
    exact Model.HEqC.comp (Model.HEqC.cur (I.proof_ctx_dual Γ) (I.vt_dual A) (proof_interpC_dual_heqC u))
      (proof_interpC_dual_heqC t)
  -- `λx. t₁`: `cur` in `M⋆` is `cocur` in `M`, and the translation denotes `id ; cocur(⟦t₁ᶜ⟧)`
  | Γ, _, _, .lam (A := A) t => by
    rw [Cmp.dc_lam]
    simp only [interpC, M.id_comp]
    exact Model.HEqC.cocur (I.proof_ctx_dual Γ) (I.vt_dual A) (proof_interpC_dual_heqC t)
  -- `t₁(v)`: `m⋆ = v*in`, and `⟦F vᵛ ⊗ k⟧ = id ; v*in`
  | _, _, _, .app (A := A) (P := P) t v => by
    rw [Cmp.dc_app, I.interpC_ssubst]
    simp only [interpC, M.id_comp]
    exact Model.HEqC.comp
      (Model.HEqC.precomp (proof_interpV_dual_heqV v) (Model.HEqC.inn (I.vt_dual A) (I.ct_dual P)))
      (proof_interpC_dual_heqC t)
  -- `⟨t₁, t₂⟩`: pairing in `M⋆` is copairing in `M`, and the match on `k` denotes
  -- `id ; [⟦t₁ᶜ⟧, ⟦t₂ᶜ⟧]`
  | _, _, _, .pair t u => by
    rw [Cmp.dc_pair]
    simp only [interpC, M.id_comp]
    exact Model.HEqC.copair (proof_interpC_dual_heqC t) (proof_interpC_dual_heqC u)
  -- `fst t₁`: `m⋆ = inl`, and `⟦inl k⟧ = id ; inl`
  | Γ, _, _, .fst (P := P) (Q := Q) t => by
    rw [Cmp.dc_fst, I.interpC_ssubst]
    simp only [interpC, M.id_comp]
    exact Model.HEqC.comp (Model.HEqC.cinl (I.proof_ctx_dual Γ) (I.ct_dual P) (I.ct_dual Q))
      (proof_interpC_dual_heqC t)
  | Γ, _, _, .snd (P := P) (Q := Q) t => by
    rw [Cmp.dc_snd, I.interpC_ssubst]
    simp only [interpC, M.id_comp]
    exact Model.HEqC.comp (Model.HEqC.cinr (I.proof_ctx_dual Γ) (I.ct_dual P) (I.ct_dual Q))
      (proof_interpC_dual_heqC t)
  -- `⟨⟩`: the map out of `∅`, and `⟦absurd k⟧ = id ; ¡`
  | Γ, Δ, _, .top => by
    rw [Cmp.dc_top]
    simp only [interpC, M.id_comp]
    exact Model.HEqC.init (I.proof_ctx_dual Γ) (I.stp_dual Δ)
  -- `inl t₁`: `m⋆ = π₁`, and `⟦fst k⟧ = id ; π₁`
  | Γ, _, _, .inl (P := P) (Q := Q) t => by
    rw [Cmp.dc_inl, I.interpC_ssubst]
    simp only [interpC, M.id_comp]
    exact Model.HEqC.comp (Model.HEqC.pfst (I.proof_ctx_dual Γ) (I.ct_dual P) (I.ct_dual Q))
      (proof_interpC_dual_heqC t)
  | Γ, _, _, .inr (P := P) (Q := Q) t => by
    rw [Cmp.dc_inr, I.interpC_ssubst]
    simp only [interpC, M.id_comp]
    exact Model.HEqC.comp (Model.HEqC.psnd (I.proof_ctx_dual Γ) (I.ct_dual P) (I.ct_dual Q))
      (proof_interpC_dual_heqC t)
  -- `match t₁ {…}`: `m⋆ = ⟨⟦u₁ᶜ⟧, ⟦u₂ᶜ⟧⟩`
  | _, _, _, .match_ t u₁ u₂ => by
    rw [Cmp.dc_match, I.interpC_ssubst]
    simp only [interpC]
    exact Model.HEqC.comp (Model.HEqC.pair (proof_interpC_dual_heqC u₁) (proof_interpC_dual_heqC u₂))
      (proof_interpC_dual_heqC t)
  -- `absurd t₁`: `m⋆` is the map to `⊤`
  | Γ, _, Q, .absurd t => by
    rw [Cmp.dc_absurd, I.interpC_ssubst]
    simp only [interpC]
    exact Model.HEqC.comp (Model.HEqC.bang (I.proof_ctx_dual Γ) (I.ct_dual Q)) (proof_interpC_dual_heqC t)
  -- `f(v)`: `v*⟦f⟧_l` on both sides, since `⟦f(vᵛ; k)⟧ = id ; v*⟦f⟧_l`
  | _, _, _, .opd f v => by
    rw [Cmp.dc_opd, interpC_oplAt]
    simp only [interpC, M.id_comp]
    exact Model.HEqC.precomp (proof_interpV_dual_heqV v)
      ((I.dual_eopD f).trans (I.eopLAt_heq f _ _).symm)
  -- `f(v; t₁)`: `m⋆ = v*⟦f⟧_d`, and `⟦let ∗ = k; f(vᵛ)⟧ = id ; v*⟦f⟧_d`
  | _, _, _, .opl f v t => by
    rw [Cmp.dc_opl, I.interpC_ssubst]
    simp only [interpC, interpC_opdAt, M.id_comp]
    exact Model.HEqC.comp
      (Model.HEqC.precomp (proof_interpV_dual_heqV v) ((I.dual_eopL f).trans (I.eopDAt_heq f _ _).symm))
      (proof_interpC_dual_heqC t)
  -- `iter s (z. t₁)`: `m⋆ = fx(⟦t₁ᶜ⟧)`.  The iteration operator of `M⋆` on its `K_d` is that of
  -- `M` on `K_l`, and the copower structures agree by `retCopow_dual`.
  | _, _, _, .iter (S₁ := S₁) (S₂ := S₂) s t => by
    rw [Cmp.dc_iter, I.interpC_ssubst, interpC_fixAt]
    simp only [interpC, M.id_comp]
    refine Model.HEqC.comp (Model.HEqC.ofDual ?_) (proof_interpC_dual_heqC s)
    exact Model.HEqC.it (M := M.toModel.dual) M.itL
      ((I.vt_dual S₁.car).trans (congrArg I.vt S₁.dl_car.symm))
      ((I.vt_dual S₂.car).trans (congrArg I.vt S₂.dl_car.symm))
      (I.ct_dual S₂.toC)
      ((retCopow_dual M.toModel I.base S₁).trans (I.labAt_heq _).symm)
      ((retCopow_dual M.toModel I.base S₂).trans (I.labAt_heq _).symm)
      (proof_interpC_dual_heqC t).dual
  -- `fix s (k₀. t₁)`: `m⋆ = it(⟦t₁ᶜ⟧)`.  The iteration operator of `M⋆` on its `K_l` is that of
  -- `M` on `K_d`, and the copower structures agree by `labCopow_dual`.
  | _, _, _, .fix (L := L) (M := L') s t => by
    rw [Cmp.dc_fix, I.interpC_ssubst, interpC_iterAt]
    simp only [interpC, M.id_comp]
    refine Model.HEqC.comp ?_ (proof_interpC_dual_heqC s)
    exact Model.HEqC.it (M := M.toModel) M.itD
      ((I.vt_dual L'.car).trans (congrArg I.vt L'.dr_car.symm))
      ((I.vt_dual L.car).trans (congrArg I.vt L.dr_car.symm))
      (I.ct_dual L.toC)
      ((labCopow_dual M.toModel I.base L').trans (I.retAt_heq _).symm)
      ((labCopow_dual M.toModel I.base L).trans (I.retAt_heq _).symm)
      (proof_interpC_dual_heqC t)
end

end Interp

end EEC

end SSA
