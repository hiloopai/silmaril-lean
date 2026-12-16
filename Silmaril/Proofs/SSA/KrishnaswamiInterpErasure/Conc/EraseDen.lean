module

public import Silmaril.SSA.KrishnaswamiInterpErasure.Conc.EraseDen.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EraseDen.lean
   Revision 69b13850639d9ae365ce4f883ed3627b6c9ebc0f. See docs/ssa/ssa-v2/krishnaswami-interp-erasure.md. -/

public section

universe u

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W}

variable {T : ThrModel I 𝒩}

/-- A thread node, then its continuation: equivariance. -/
private theorem smul_thr₀ {X : Type} [Nominal 𝔸 X] (π : FinPerm 𝔸) (k : ThrKind.{0})
    (v v' : ThrKind.Arg 𝔸 k) (hv : π • v = v')
    (κ κ' : ThrKind.Ret 𝔸 k → Tree (thrSig 𝔸 I.sig).R X) (hκ : ∀ b, π • κ (π⁻¹ • b) = κ' b) :
    π • Tree.bind (Tree.thrOp₀ (S := I.sig) k v) κ =
      Tree.bind (Tree.thrOp₀ (S := I.sig) k v') κ' :=
  (Tree.smul_bind π _ _).trans
    (congr (congrArg Tree.bind ((Tree.smul_thrOp₀ π k v).trans (congrArg _ hv))) (funext hκ))

theorem _root_.SSA.Designated.ETm.proof_tree_smul (π : FinPerm 𝔸) : {Γ : Ctx S} → {l : S.LTy} → {P : S.CTy} →
    (t : ETm 𝒩 Γ l P) → (γ : I.env Γ) →
    ErasedSemRel I π l P (t.tree T γ) (t.tree T (π • γ))
  | _, _, _, .stoup, _ => fun e => Tree.smul_ret π e
  | _, _, _, .fst t, γ => fun e => ETm.proof_tree_smul π t γ (.inl e)
  | _, _, _, .snd t, γ => fun e => ETm.proof_tree_smul π t γ (.inr e)
  | _, _, _, .pair t s, γ => fun e =>
      match e with
      | .inl e => ETm.proof_tree_smul π t γ e
      | .inr e => ETm.proof_tree_smul π s γ e
  | _, _, _, .top, _ => fun e => e.elim
  | _, _, _, .lam r, γ => fun a => ETm.proof_tree_smul π r (γ, a)
  | _, _, _, .fix s t, γ => fun e => by
      simp only [ETm.tree]
      rw [Tree.smul_bind, Tree.smul_dagger π (ETm.proof_tree_smul π t γ) e]
      congr 1
      funext x
      have := ETm.proof_tree_smul π s γ (π⁻¹ • x)
      rw [smul_inv_smul] at this
      exact this
  | _, _, _, .app t v, γ => by
      simp only [ETm.tree]
      rw [I.val_smul]
      exact ETm.proof_tree_smul π t γ _
  | _, _, _, .let_ v r, γ => by
      simp only [ETm.tree]
      rw [I.val_smul]
      exact ETm.proof_tree_smul π r (γ, I.val v γ)
  | _, _, _, .op f v r, γ => by
      simp only [ETm.tree]
      show π • Tree.bind _ _ = _
      rw [Tree.smul_bind, Tree.smul_thr, I.smul_act, I.val_smul]
      congr 1
      funext x
      have h : π • ETm.tree T r (γ, π⁻¹ • x) = ETm.tree T r (π • ((γ, π⁻¹ • x) : I.env (_ :: _))) :=
        ETm.proof_tree_smul π r (γ, π⁻¹ • x)
      rw [h]
      show ETm.tree T r (π • γ, π • π⁻¹ • x) = _
      rw [smul_inv_smul]
  | _, _, _, .letpair v r, γ => by
      simp only [ETm.tree]
      rw [I.val_smul]
      exact ETm.proof_tree_smul π r ((γ, (I.val v γ).1), (I.val v γ).2)
  | _, _, _, .case v r₁ r₂, γ => by
      simp only [ETm.tree]
      rw [I.val_smul]
      cases h : I.val v γ with
      | inl a => exact ETm.proof_tree_smul π r₁ (γ, a)
      | inr b => exact ETm.proof_tree_smul π r₂ (γ, b)
  | _, _, _, .abort v, γ => (I.val v γ).elim
  | _, _, .lab _, .slet t u, γ => fun e => by
      simp only [ETm.tree]
      rw [Tree.smul_bind, ETm.proof_tree_smul π u γ e]
      congr 1
      funext x
      have := ETm.proof_tree_smul π t γ (π⁻¹ • x)
      rw [smul_inv_smul] at this
      exact this
  | _, _, .reg, .slet t u, γ => by
      simp only [ETm.tree]
      show π • Tree.bind _ _ = _
      have h : π • ETm.tree T u γ = ETm.tree T u (π • γ) := ETm.proof_tree_smul π u γ
      rw [Tree.smul_bind, h]
      congr 1
      funext x
      have := ETm.proof_tree_smul π t γ (π⁻¹ • x)
      rw [smul_inv_smul] at this
      exact this
  | _, _, _, .fork c r, γ => by
      simp only [ETm.tree]
      refine smul_thr₀ π .fork _ _ rfl _ _ fun b => ?_
      cases b with
      | inl a =>
        show π • ETm.tree T r (γ, T.tidN.of (π⁻¹ • a)) = ETm.tree T r (π • γ, T.tidN.of a)
        have := ETm.proof_tree_smul π r (γ, T.tidN.of (π⁻¹ • a))
        rw [this]
        show ETm.tree T r (π • γ, π • T.tidN.of (π⁻¹ • a)) = _
        rw [← T.tidN.of_smul]
        exact congrArg (fun x => ETm.tree T r (π • γ, T.tidN.of x)) (smul_inv_smul π a)
      | inr u =>
        show π • Tree.bind (ETm.tree T c γ) (fun _ => Tree.stop₀) =
          Tree.bind (ETm.tree T c (π • γ)) _
        have h : π • ETm.tree T c γ = ETm.tree T c (π • γ) := ETm.proof_tree_smul π c γ
        rw [Tree.smul_bind, h]
        exact congrArg _ (funext fun _ => Tree.smul_stop₀ π)
  | _, _, _, .join v r, γ => by
      simp only [ETm.tree]
      refine smul_thr₀ π .join _ _ ?_ _ _ fun _ => ETm.proof_tree_smul π r γ
      show π (T.tidN.nm (I.val v γ)) = _
      rw [I.val_smul, T.tidN.nm_smul]
  | _, _, _, .detach v r, γ => by
      simp only [ETm.tree]
      refine smul_thr₀ π .detach _ _ ?_ _ _ fun _ => ETm.proof_tree_smul π r γ
      show π (T.tidN.nm (I.val v γ)) = _
      rw [I.val_smul, T.tidN.nm_smul]
  | _, _, _, .newlock r, γ => by
      simp only [ETm.tree]
      have key : ∀ ℓ : 𝔸, π • ETm.tree T r (γ, T.lckN.of (π⁻¹ • ℓ)) =
          ETm.tree T r (π • γ, T.lckN.of ℓ) := by
        intro ℓ
        have := ETm.proof_tree_smul π r (γ, T.lckN.of (π⁻¹ • ℓ))
        rw [this]
        show ETm.tree T r (π • γ, π • T.lckN.of (π⁻¹ • ℓ)) = _
        rw [← T.lckN.of_smul]
        exact congrArg (fun x => ETm.tree T r (π • γ, T.lckN.of x)) (smul_inv_smul π ℓ)
      exact smul_thr₀ π .newlock _ _ rfl _ _ key
  | _, _, _, .acquire v r, γ => by
      simp only [ETm.tree]
      refine smul_thr₀ π .acquire _ _ ?_ _ _ fun _ => ETm.proof_tree_smul π r γ
      show π (T.lckN.nm (I.val v γ)) = _
      rw [I.val_smul, T.lckN.nm_smul]
  | _, _, _, .release v r, γ => by
      simp only [ETm.tree]
      refine smul_thr₀ π .release _ _ ?_ _ _ fun _ => ETm.proof_tree_smul π r γ
      show π (T.lckN.nm (I.val v γ)) = _
      rw [I.val_smul, T.lckN.nm_smul]
  | _, _, _, .destroy v r, γ => by
      simp only [ETm.tree]
      refine smul_thr₀ π .destroy _ _ ?_ _ _ fun _ => ETm.proof_tree_smul π r γ
      show π (T.lckN.nm (I.val v γ)) = _
      rw [I.val_smul, T.lckN.nm_smul]

theorem _root_.SSA.Designated.ETm.proof_tree_ren : {Γ Δ : Ctx S} → {l : S.LTy} → {P : S.CTy} →
    (t : ETm 𝒩 Γ l P) → (ρ : Ren Γ Δ) → (δ : I.env Δ) →
    (t.ren ρ).tree T δ = t.tree T (I.renEnv ρ δ)
  | _, _, _, _, .stoup, _, _ => rfl
  | _, _, _, _, .fst t, ρ, δ => by
      simp only [ETm.ren, ETm.tree]
      rw [ETm.proof_tree_ren t ρ δ]
  | _, _, _, _, .snd t, ρ, δ => by
      simp only [ETm.ren, ETm.tree]
      rw [ETm.proof_tree_ren t ρ δ]
  | _, _, _, _, .pair t s, ρ, δ => by
      simp only [ETm.ren, ETm.tree]
      rw [ETm.proof_tree_ren t ρ δ, ETm.proof_tree_ren s ρ δ]
  | _, _, _, _, .top, _, _ => rfl
  | _, _, _, _, .lam r, ρ, δ => by
      simp only [ETm.ren, ETm.tree]
      funext a
      rw [ETm.proof_tree_ren r ρ.lift, I.renEnv_lift]
  | _, _, _, _, .fix s t, ρ, δ => by
      simp only [ETm.ren, ETm.tree]
      rw [ETm.proof_tree_ren t ρ δ, ETm.proof_tree_ren s ρ δ]
  | _, _, _, _, .app t v, ρ, δ => by
      simp only [ETm.ren, ETm.tree]
      rw [ETm.proof_tree_ren t ρ δ, I.val_ren]
  | _, _, _, _, .let_ v r, ρ, δ => by
      simp only [ETm.ren, ETm.tree]
      rw [ETm.proof_tree_ren r ρ.lift, I.val_ren, I.renEnv_lift]
  | _, _, _, _, .op f v r, ρ, δ => by
      simp only [ETm.ren, ETm.tree]
      rw [I.val_ren]
      congr 1
      funext a
      rw [ETm.proof_tree_ren r ρ.lift, I.renEnv_lift]
  | _, _, _, _, .letpair v r, ρ, δ => by
      simp only [ETm.ren, ETm.tree]
      rw [ETm.proof_tree_ren r ρ.lift.lift, I.val_ren, I.renEnv_lift, I.renEnv_lift]
  | _, _, _, _, .case v r₁ r₂, ρ, δ => by
      simp only [ETm.ren, ETm.tree]
      rw [I.val_ren]
      cases I.val v (I.renEnv ρ δ) with
      | inl a => simp only; rw [ETm.proof_tree_ren r₁ ρ.lift, I.renEnv_lift]
      | inr b => simp only; rw [ETm.proof_tree_ren r₂ ρ.lift, I.renEnv_lift]
  | _, _, _, _, .abort v, ρ, δ => (I.val v (I.renEnv ρ δ)).elim
  | _, _, _, .lab _, .slet t u, ρ, δ => by
      simp only [ETm.ren, ETm.tree]
      rw [ETm.proof_tree_ren t ρ δ, ETm.proof_tree_ren u ρ δ]
  | _, _, _, .reg, .slet t u, ρ, δ => by
      simp only [ETm.ren, ETm.tree]
      rw [ETm.proof_tree_ren t ρ δ, ETm.proof_tree_ren u ρ δ]
  | _, _, _, _, .fork c r, ρ, δ => by
      simp only [ETm.ren, ETm.tree]
      congr 1
      funext b
      cases b with
      | inl a => simp only; rw [ETm.proof_tree_ren r ρ.lift, I.renEnv_lift]
      | inr u => simp only; rw [ETm.proof_tree_ren c ρ δ]
  | _, _, _, _, .join v r, ρ, δ => by
      simp only [ETm.ren, ETm.tree]
      rw [I.val_ren, ETm.proof_tree_ren r ρ δ]
  | _, _, _, _, .detach v r, ρ, δ => by
      simp only [ETm.ren, ETm.tree]
      rw [I.val_ren, ETm.proof_tree_ren r ρ δ]
  | _, _, _, _, .newlock r, ρ, δ => by
      simp only [ETm.ren, ETm.tree]
      congr 1
      funext ℓ
      rw [ETm.proof_tree_ren r ρ.lift, I.renEnv_lift]
  | _, _, _, _, .acquire v r, ρ, δ => by
      simp only [ETm.ren, ETm.tree]
      rw [I.val_ren, ETm.proof_tree_ren r ρ δ]
  | _, _, _, _, .release v r, ρ, δ => by
      simp only [ETm.ren, ETm.tree]
      rw [I.val_ren, ETm.proof_tree_ren r ρ δ]
  | _, _, _, _, .destroy v r, ρ, δ => by
      simp only [ETm.ren, ETm.tree]
      rw [I.val_ren, ETm.proof_tree_ren r ρ δ]

theorem _root_.SSA.Designated.ETm.proof_tree_subst : {Γ Δ : Ctx S} → {l : S.LTy} → {P : S.CTy} →
    (t : ETm 𝒩 Γ l P) → (σ : Subst Γ Δ) → (δ : I.env Δ) →
    (t.subst σ).tree T δ = t.tree T (I.substEnv σ δ)
  | _, _, _, _, .stoup, _, _ => rfl
  | _, _, _, _, .fst t, σ, δ => by
      simp only [ETm.subst, ETm.tree]
      rw [ETm.proof_tree_subst t σ δ]
  | _, _, _, _, .snd t, σ, δ => by
      simp only [ETm.subst, ETm.tree]
      rw [ETm.proof_tree_subst t σ δ]
  | _, _, _, _, .pair t s, σ, δ => by
      simp only [ETm.subst, ETm.tree]
      rw [ETm.proof_tree_subst t σ δ, ETm.proof_tree_subst s σ δ]
  | _, _, _, _, .top, _, _ => rfl
  | _, _, _, _, .lam r, σ, δ => by
      simp only [ETm.subst, ETm.tree]
      funext a
      rw [ETm.proof_tree_subst r σ.lift, I.substEnv_lift]
  | _, _, _, _, .fix s t, σ, δ => by
      simp only [ETm.subst, ETm.tree]
      rw [ETm.proof_tree_subst t σ δ, ETm.proof_tree_subst s σ δ]
  | _, _, _, _, .app t v, σ, δ => by
      simp only [ETm.subst, ETm.tree]
      rw [ETm.proof_tree_subst t σ δ, I.val_subst]
  | _, _, _, _, .let_ v r, σ, δ => by
      simp only [ETm.subst, ETm.tree]
      rw [ETm.proof_tree_subst r σ.lift, I.val_subst, I.substEnv_lift]
  | _, _, _, _, .op f v r, σ, δ => by
      simp only [ETm.subst, ETm.tree]
      rw [I.val_subst]
      congr 1
      funext a
      rw [ETm.proof_tree_subst r σ.lift, I.substEnv_lift]
  | _, _, _, _, .letpair v r, σ, δ => by
      simp only [ETm.subst, ETm.tree]
      rw [ETm.proof_tree_subst r σ.lift.lift, I.val_subst, I.substEnv_lift, I.substEnv_lift]
  | _, _, _, _, .case v r₁ r₂, σ, δ => by
      simp only [ETm.subst, ETm.tree]
      rw [I.val_subst]
      cases I.val v (I.substEnv σ δ) with
      | inl a => simp only; rw [ETm.proof_tree_subst r₁ σ.lift, I.substEnv_lift]
      | inr b => simp only; rw [ETm.proof_tree_subst r₂ σ.lift, I.substEnv_lift]
  | _, _, _, _, .abort v, σ, δ => (I.val v (I.substEnv σ δ)).elim
  | _, _, _, .lab _, .slet t u, σ, δ => by
      simp only [ETm.subst, ETm.tree]
      rw [ETm.proof_tree_subst t σ δ, ETm.proof_tree_subst u σ δ]
  | _, _, _, .reg, .slet t u, σ, δ => by
      simp only [ETm.subst, ETm.tree]
      rw [ETm.proof_tree_subst t σ δ, ETm.proof_tree_subst u σ δ]
  | _, _, _, _, .fork c r, σ, δ => by
      simp only [ETm.subst, ETm.tree]
      congr 1
      funext b
      cases b with
      | inl a => simp only; rw [ETm.proof_tree_subst r σ.lift, I.substEnv_lift]
      | inr u => simp only; rw [ETm.proof_tree_subst c σ δ]
  | _, _, _, _, .join v r, σ, δ => by
      simp only [ETm.subst, ETm.tree]
      rw [I.val_subst, ETm.proof_tree_subst r σ δ]
  | _, _, _, _, .detach v r, σ, δ => by
      simp only [ETm.subst, ETm.tree]
      rw [I.val_subst, ETm.proof_tree_subst r σ δ]
  | _, _, _, _, .newlock r, σ, δ => by
      simp only [ETm.subst, ETm.tree]
      congr 1
      funext ℓ
      rw [ETm.proof_tree_subst r σ.lift, I.substEnv_lift]
  | _, _, _, _, .acquire v r, σ, δ => by
      simp only [ETm.subst, ETm.tree]
      rw [I.val_subst, ETm.proof_tree_subst r σ δ]
  | _, _, _, _, .release v r, σ, δ => by
      simp only [ETm.subst, ETm.tree]
      rw [I.val_subst, ETm.proof_tree_subst r σ δ]
  | _, _, _, _, .destroy v r, σ, δ => by
      simp only [ETm.subst, ETm.tree]
      rw [I.val_subst, ETm.proof_tree_subst r σ δ]

theorem Interpretation.proof_erases_act (I : Interpretation 𝔸 𝒟 W) (f : S.EOp) (a : I.ty (S.esrc f)) :
    I.Erases (Tree.thr (𝔸 := 𝔸) (I.act f a)) (Tree.thr (𝔸 := 𝔸) (I.act f a)) := by
  show I.Erases (Tree.thr (𝔸 := 𝔸) (Tree.node _ Tree.ret))
    (Tree.thr (𝔸 := 𝔸) (Tree.node _ Tree.ret))
  rw [Tree.thr_node]
  exact Tree.Erases.node (fun h => h) fun b =>
    (Tree.thr_ret (𝔸 := 𝔸) (S := I.sig) b).symm ▸ Tree.Erases.ret b

theorem Interpretation.proof_thr_observe_bind (I : Interpretation 𝔸 𝒟 W) (A : S.Ty) (𝓟 : Fam 𝔸 (I.ty A) W) {X : Type}
    (k : I.ty A → Tree (thrSig 𝔸 I.sig).R X) :
    Tree.bind (Tree.thr (𝔸 := 𝔸) (I.observe A 𝓟)) k =
      Tree.node (⟨.inl (.inr (.observe A)), 𝓟⟩ : (thrSig 𝔸 I.sig).Act) k := by
  have h1 : Tree.thr (𝔸 := 𝔸) (I.observe A 𝓟) =
      Tree.node (⟨.inl (.inr (.observe A)), 𝓟⟩ : (thrSig 𝔸 I.sig).Act) Tree.ret :=
    (Tree.thr_node (𝔸 := 𝔸) (⟨.inr (.observe A), 𝓟⟩ : I.sig.Act) Tree.ret).trans
      (congrArg (Tree.node _) (funext fun b => Tree.thr_ret (𝔸 := 𝔸) (S := I.sig) b))
  rw [h1]
  exact (Tree.bind_node (R := (thrSig 𝔸 I.sig).R)
    (⟨.inl (.inr (.observe A)), 𝓟⟩ : (thrSig 𝔸 I.sig).Act) Tree.ret k).trans
    (congrArg (Tree.node _) (funext fun b : I.ty A =>
      Tree.ret_bind (R := (thrSig 𝔸 I.sig).R) b k))

/-- A thread node of a term and of its erasure, with the continuations. -/
private theorem erases_thr {X : Type} (k : ThrKind.{0}) (v : ThrKind.ArgF 𝔸 T.Fml k)
    (v' : ThrKind.Arg 𝔸 k) (hv : ThrKind.forgetArg 𝔸 T.Fml k v = v')
    (κ : ThrKind.Ret 𝔸 k → T.Tr X) (κ' : ThrKind.Ret 𝔸 k → Tree (thrSig 𝔸 I.sig).R X)
    (hκ : ∀ b, I.Erases (Tree.forget (κ b)) (κ' b)) :
    I.Erases (Tree.forget (Tree.bind (Tree.thrOp (S := I.sig) k v) κ))
      (Tree.bind (Tree.thrOp₀ (S := I.sig) k v') κ') := by
  rw [Tree.forget_thrOp_bind, hv, Tree.thrOp₀_bind, Tree.thrOp₀_bind]
  exact Tree.Erases.node (not_obAct_inr _ k v') hκ

theorem CTm.proof_den_erased : {Γ : Ctx S} → {ξ : Comp Γ} → {l : S.LTy} → {P : S.CTy} →
    (t : CTm T Γ ξ l P) → (γ : I.env Γ) → ErasureRel T l P (t.den γ) (t.erased.tree T (I.cenv ξ γ))
  | _, _, _, _, .stoup, _ => fun e => by
      simp only [CTm.den, CTm.erased, ETm.tree]
      rw [Tree.forget_ret]
      exact Tree.Erases.ret e
  | _, _, _, _, .fst t, γ => fun e => CTm.proof_den_erased t γ (.inl e)
  | _, _, _, _, .snd t, γ => fun e => CTm.proof_den_erased t γ (.inr e)
  | _, _, _, _, .pair t s, γ => fun e =>
      match e with
      | .inl e => CTm.proof_den_erased t γ e
      | .inr e => CTm.proof_den_erased s γ e
  | _, _, _, _, .top, _ => fun e => e.elim
  | _, _, _, _, .lam r, γ => fun a => by
      have h := CTm.proof_den_erased r (γ, a)
      rw [I.cenv_c] at h
      exact h
  | _, _, _, _, .fix s t, γ => fun e => by
      simp only [CTm.den, CTm.erased, ETm.tree]
      rw [Tree.forget_bind, Tree.forget_dagger]
      exact Tree.Erases.bind (Tree.Erases.dagger (fun x => CTm.proof_den_erased t γ x) e)
        fun x => CTm.proof_den_erased s γ x
  | _, _, _, _, .app t v, γ => by
      simp only [CTm.den, CTm.erased, ETm.tree]
      rw [I.val_lg]
      exact CTm.proof_den_erased t γ _
  | _, _, _, _, .let_ v r, γ => by
      simp only [CTm.den, CTm.erased, ETm.tree]
      rw [I.val_lg]
      have h := CTm.proof_den_erased r (γ, I.val v (I.cenv _ γ))
      rw [I.cenv_c] at h
      exact h
  | _, _, _, _, .op f v r, γ => by
      simp only [CTm.den, CTm.erased, ETm.tree]
      show I.Erases (Tree.forget _) _
      rw [Tree.forget_bind, Tree.forget_thrF, I.val_lg]
      refine Tree.Erases.bind (I.proof_erases_act f _) fun a => ?_
      have h := CTm.proof_den_erased r (γ, a)
      rw [I.cenv_c] at h
      exact h
  | _, _, _, _, .letpair v r, γ => by
      simp only [CTm.den, CTm.erased, ETm.tree]
      rw [I.val_lg]
      have h := CTm.proof_den_erased r ((γ, (I.val v (I.cenv _ γ)).1), (I.val v (I.cenv _ γ)).2)
      rw [I.cenv_c, I.cenv_c] at h
      exact h
  | _, _, _, _, .case v r₁ r₂, γ => by
      simp only [CTm.den, CTm.erased, ETm.tree]
      rw [I.val_lg]
      cases I.val v (I.cenv _ γ) with
      | inl a =>
        have h := CTm.proof_den_erased r₁ (γ, a)
        rw [I.cenv_c] at h
        exact h
      | inr b =>
        have h := CTm.proof_den_erased r₂ (γ, b)
        rw [I.cenv_c] at h
        exact h
  | _, _, _, _, .abort v, γ => (I.val v.lg γ).elim
  | _, _, _, .lab _, .slet t u, γ => fun e => by
      simp only [CTm.den, CTm.erased, ETm.tree]
      rw [Tree.forget_bind]
      exact Tree.Erases.bind (CTm.proof_den_erased u γ e) fun x => CTm.proof_den_erased t γ x
  | _, _, _, .reg, .slet t u, γ => by
      simp only [CTm.den, CTm.erased, ETm.tree]
      show I.Erases (Tree.forget _) _
      rw [Tree.forget_bind]
      exact Tree.Erases.bind (CTm.proof_den_erased u γ) fun x => CTm.proof_den_erased t γ x
  | _, ξ, _, _, .observe A P r, γ => by
      simp only [CTm.den, CTm.erased]
      show I.Erases (Tree.forget _) _
      rw [Tree.forget_bind, Tree.forget_thrF, I.proof_thr_observe_bind]
      refine Tree.Erases.ob trivial fun a => ?_
      have h := CTm.proof_den_erased r (γ, a)
      have e : I.cenv (ξ.g (A := A)) ((γ, a) : I.env (A :: _)) = I.cenv ξ γ := I.cenv_g ξ γ a
      rw [e] at h
      exact h
  | _, _, _, _, .fork P Q c r, γ => by
      simp only [CTm.den, CTm.erased, ETm.tree]
      refine erases_thr .fork _ _ rfl _ _ fun b => ?_
      cases b with
      | inl a =>
        have h := CTm.proof_den_erased r (γ, T.tidN.of a)
        rw [I.cenv_c] at h
        exact h
      | inr u =>
        show I.Erases (Tree.forget (Tree.bind (c.den γ) fun _ => Tree.stopT)) _
        rw [Tree.forget_bind]
        refine Tree.Erases.bind (CTm.proof_den_erased c γ) fun _ => ?_
        rw [Tree.forget_stopT, Tree.stop₀_eq]
        exact Tree.Erases.node (not_obAct_inr _ _ _) fun e => e.elim
  | _, _, _, _, .join v r, γ => by
      simp only [CTm.den, CTm.erased, ETm.tree]
      rw [I.val_lg]
      exact erases_thr .join _ _ rfl _ _ fun _ => CTm.proof_den_erased r γ
  | _, _, _, _, .detach v r, γ => by
      simp only [CTm.den, CTm.erased, ETm.tree]
      rw [I.val_lg]
      exact erases_thr .detach _ _ rfl _ _ fun _ => CTm.proof_den_erased r γ
  | _, _, _, _, .newlock R r, γ => by
      simp only [CTm.den, CTm.erased, ETm.tree]
      refine erases_thr .newlock _ _ rfl _ _ fun ℓ => ?_
      have h := CTm.proof_den_erased r (γ, T.lckN.of ℓ)
      rw [I.cenv_c] at h
      exact h
  | _, _, _, _, .acquire v r, γ => by
      simp only [CTm.den, CTm.erased, ETm.tree]
      rw [I.val_lg]
      exact erases_thr .acquire _ _ rfl _ _ fun _ => CTm.proof_den_erased r γ
  | _, _, _, _, .release v r, γ => by
      simp only [CTm.den, CTm.erased, ETm.tree]
      rw [I.val_lg]
      exact erases_thr .release _ _ rfl _ _ fun _ => CTm.proof_den_erased r γ
  | _, _, _, _, .destroy v r, γ => by
      simp only [CTm.den, CTm.erased, ETm.tree]
      rw [I.val_lg]
      exact erases_thr .destroy _ _ rfl _ _ fun _ => CTm.proof_den_erased r γ

end Ref

end SSA.Designated
