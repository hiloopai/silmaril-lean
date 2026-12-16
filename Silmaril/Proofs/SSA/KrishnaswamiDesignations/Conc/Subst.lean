module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Subst.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/Subst.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

public section

noncomputable section

universe u

namespace SSA.Designated

open _root_.SSA.Ref

open Nom

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩}

namespace CTm

theorem proof_den_subst : {Γ Δ : Ctx S} → {ξ : Comp Γ} → {ζ : Comp Δ} → {l : S.LTy} → {P : S.CTy} →
    (t : CTm T Γ ξ l P) →
    (σ : MSubst ξ ζ) → (δ : I.env Δ) → (t.subst σ).den δ = t.den (I.substEnv σ.all δ)
  | _, _, _, _, _, _, .stoup, _, _ => rfl
  | _, _, _, _, _, _, .fst t, σ, δ => by
      simp only [subst, den]
      rw [proof_den_subst t σ δ]
  | _, _, _, _, _, _, .snd t, σ, δ => by
      simp only [subst, den]
      rw [proof_den_subst t σ δ]
  | _, _, _, _, _, _, .pair t s, σ, δ => by
      simp only [subst, den]
      rw [proof_den_subst t σ δ, proof_den_subst s σ δ]
  | _, _, _, _, _, _, .top, _, _ => rfl
  | _, _, _, _, _, _, .lam r, σ, δ => by
      simp only [subst, den]
      funext a
      erw [proof_den_subst r σ.liftC, I.substEnv_lift]
  | _, _, _, _, _, _, .fix s t, σ, δ => by
      simp only [subst, den]
      rw [proof_den_subst t σ δ, proof_den_subst s σ δ]
  | _, _, _, _, _, _, .app t v, σ, δ => by
      simp only [subst, den]
      rw [proof_den_subst t σ δ, Tm.lg_subst, I.val_subst]
  | _, _, _, _, _, _, .let_ v r, σ, δ => by
      simp only [subst, den]
      erw [proof_den_subst r σ.liftC, Tm.lg_subst, I.val_subst, I.substEnv_lift]
  | _, _, _, _, _, _, .op f v r, σ, δ => by
      simp only [subst, den]
      rw [Tm.lg_subst, I.val_subst]
      congr 1
      funext a
      erw [proof_den_subst r σ.liftC, I.substEnv_lift]
  | _, _, _, _, _, _, .letpair v r, σ, δ => by
      simp only [subst, den]
      erw [proof_den_subst r σ.liftC.liftC, Tm.lg_subst, I.val_subst, I.substEnv_lift, I.substEnv_lift]
  | _, _, _, _, _, _, .case v r₁ r₂, σ, δ => by
      simp only [subst, den]
      rw [Tm.lg_subst, I.val_subst]
      cases I.val v.lg (I.substEnv σ.all δ) with
      | inl a => simp only; erw [proof_den_subst r₁ σ.liftC, I.substEnv_lift]
      | inr b => simp only; erw [proof_den_subst r₂ σ.liftC, I.substEnv_lift]
  | _, _, _, _, _, _, .abort v, σ, δ => (I.val v.lg (I.substEnv σ.all δ)).elim
  | _, _, _, _, _, .lab _, .slet t u, σ, δ => by
      simp only [subst, den]
      rw [proof_den_subst t σ δ, proof_den_subst u σ δ]
  | _, _, _, _, _, .reg, .slet t u, σ, δ => by
      simp only [subst, den]
      rw [proof_den_subst t σ δ, proof_den_subst u σ δ]
  | _, _, _, _, _, _, .observe A P r, σ, δ => by
      simp only [subst, den]
      rw [RTm.fam_substS]
      congr 1
      funext a
      erw [proof_den_subst r σ.liftG, I.substEnv_lift]
  | _, _, _, _, _, _, .fork P Q c r, σ, δ => by
      simp only [subst, den, FmlIn.subst_at]
      congr 1
      funext b
      cases b with
      | inl a => simp only; erw [proof_den_subst r σ.liftC, I.substEnv_lift]
      | inr u => simp only; rw [proof_den_subst c σ δ]
  | _, _, _, _, _, _, .join v r, σ, δ => by
      simp only [subst, den]
      rw [Tm.lg_subst, I.val_subst, proof_den_subst r σ δ]
  | _, _, _, _, _, _, .detach v r, σ, δ => by
      simp only [subst, den]
      rw [Tm.lg_subst, I.val_subst, proof_den_subst r σ δ]
  | _, _, _, _, _, _, .newlock R r, σ, δ => by
      simp only [subst, den, FmlIn.subst_at]
      congr 1
      funext ℓ
      erw [proof_den_subst r σ.liftC, I.substEnv_lift]
  | _, _, _, _, _, _, .acquire v r, σ, δ => by
      simp only [subst, den]
      rw [Tm.lg_subst, I.val_subst, proof_den_subst r σ δ]
  | _, _, _, _, _, _, .release v r, σ, δ => by
      simp only [subst, den]
      rw [Tm.lg_subst, I.val_subst, proof_den_subst r σ δ]
  | _, _, _, _, _, _, .destroy v r, σ, δ => by
      simp only [subst, den]
      rw [Tm.lg_subst, I.val_subst, proof_den_subst r σ δ]

/-- A region under one binder, in the composite: the weakened label term is the label term. -/
private theorem ssubst_under {Γ : Ctx S} {ξ : Comp Γ} {l₀ l : S.LTy} {A : S.Ty}
    (r : CTm T (A :: Γ) ξ.c l .reg)
    (θ : CTm T Γ ξ l₀ (.lab l)) (γ : I.env Γ) (a : I.ty A)
    (ih : (r.ssubst θ.wk).den ((γ, a) : I.env (A :: Γ)) = (CTm.slet θ.wk r).den (γ, a)) :
    (r.ssubst θ.wk).den ((γ, a) : I.env (A :: Γ)) =
      Tree.bind (r.den ((γ, a) : I.env (A :: Γ))) (θ.den γ) := by
  rw [ih]
  show Tree.bind (r.den ((γ, a) : I.env (A :: Γ))) (θ.wk.den ((γ, a) : I.env (A :: Γ))) = _
  rw [den_wk]

/-- A step that returns a value, then a region: composition goes under the step. -/
private theorem ssubst_step {Γ : Ctx S} {ξ : Comp Γ} {l₀ l : S.LTy} {A : S.Ty} {X : Type}
    (c : T.Tr X)
    (j : X → I.ty A) (r : CTm T (A :: Γ) ξ.c l .reg) (θ : CTm T Γ ξ l₀ (.lab l)) (γ : I.env Γ)
    (ih : ∀ δ : I.env (A :: Γ), (r.ssubst θ.wk).den δ = (CTm.slet θ.wk r).den δ) :
    Tree.bind c (fun x => (r.ssubst θ.wk).den ((γ, j x) : I.env (A :: Γ))) =
      Tree.bind (Tree.bind c fun x => r.den ((γ, j x) : I.env (A :: Γ))) (θ.den γ) := by
  rw [Tree.bind_assoc]
  exact congrArg _ (funext fun x => ssubst_under r θ γ (j x) (ih _))

/-- A step that returns nothing, then a region: composition goes under the step. -/
private theorem ssubst_seq {Γ : Ctx S} {ξ : Comp Γ} {l₀ l : S.LTy} {X : Type} (c : T.Tr X)
    (r : CTm T Γ ξ l .reg) (θ : CTm T Γ ξ l₀ (.lab l)) (γ : I.env Γ)
    (ih : (r.ssubst θ).den γ = (CTm.slet θ r).den γ) :
    Tree.bind c (fun _ => (r.ssubst θ).den γ) =
      Tree.bind (Tree.bind c fun _ => r.den γ) (θ.den γ) := by
  rw [Tree.bind_assoc, ih]
  rfl

theorem proof_den_ssubst : {Γ : Ctx S} → {ξ : Comp Γ} → {l₀ l : S.LTy} → {P : S.CTy} →
    (u : CTm T Γ ξ l P) →
    (θ : CTm T Γ ξ l₀ (.lab l)) → (γ : I.env Γ) → (u.ssubst θ).den γ = (CTm.slet θ u).den γ
  | _, _, _, _, _, .stoup, θ, γ => by
      funext e
      show θ.den γ e = Tree.bind (Tree.ret e) (θ.den γ)
      rw [Tree.ret_bind]
  | _, _, _, _, _, .fst t, θ, γ => by
      funext e
      show (t.ssubst θ).den γ (.inl e) = _
      rw [proof_den_ssubst t θ γ]
      rfl
  | _, _, _, _, _, .snd t, θ, γ => by
      funext e
      show (t.ssubst θ).den γ (.inr e) = _
      rw [proof_den_ssubst t θ γ]
      rfl
  | _, _, _, _, _, .pair t s, θ, γ => by
      funext e
      cases e with
      | inl e =>
        show (t.ssubst θ).den γ e = _
        rw [proof_den_ssubst t θ γ]
        rfl
      | inr e =>
        show (s.ssubst θ).den γ e = _
        rw [proof_den_ssubst s θ γ]
        rfl
  | _, _, _, _, _, .top, _, _ => by
      funext e
      exact e.elim
  | _, _, _, _, _, .lam r, θ, γ => by
      funext a
      exact ssubst_under r θ γ a (proof_den_ssubst r θ.wk _)
  | _, _, _, _, _, .fix s t, θ, γ => by
      funext e
      show Tree.bind (Tree.dagger (t.den γ) e) ((s.ssubst θ).den γ) =
        Tree.bind (Tree.bind (Tree.dagger (t.den γ) e) (s.den γ)) (θ.den γ)
      rw [proof_den_ssubst s θ γ, Tree.bind_assoc]
      rfl
  | _, _, _, _, _, .app t v, θ, γ => by
      show (t.ssubst θ).den γ (I.val v.lg γ) = _
      rw [proof_den_ssubst t θ γ]
      rfl
  | _, _, _, _, _, .let_ v r, θ, γ => ssubst_under r θ γ (I.val v.lg γ) (proof_den_ssubst r θ.wk _)
  | _, _, _, _, _, .op f v r, θ, γ => ssubst_step _ id r θ γ (proof_den_ssubst r θ.wk)
  | _, _, _, _, _, .letpair v r, θ, γ => by
      show (r.ssubst θ.wk.wk).den ((γ, (I.val v.lg γ).1), (I.val v.lg γ).2) =
        Tree.bind (r.den ((γ, (I.val v.lg γ).1), (I.val v.lg γ).2)) (θ.den γ)
      rw [proof_den_ssubst r θ.wk.wk _]
      show Tree.bind (r.den ((γ, (I.val v.lg γ).1), (I.val v.lg γ).2))
        (θ.wk.wk.den ((γ, (I.val v.lg γ).1), (I.val v.lg γ).2)) = _
      rw [den_wk, den_wk]
  | _, _, _, _, _, .case v r₁ r₂, θ, γ => by
      simp only [ssubst, den]
      cases I.val v.lg γ with
      | inl a => exact ssubst_under r₁ θ γ a (proof_den_ssubst r₁ θ.wk _)
      | inr b => exact ssubst_under r₂ θ γ b (proof_den_ssubst r₂ θ.wk _)
  | _, _, _, _, _, .abort v, _, γ => (I.val v.lg γ).elim
  | _, _, _, _, .lab _, .slet t u, θ, γ => by
      funext e
      show Tree.bind (u.den γ e) ((t.ssubst θ).den γ) =
        Tree.bind (Tree.bind (u.den γ e) (t.den γ)) (θ.den γ)
      rw [proof_den_ssubst t θ γ, Tree.bind_assoc]
      rfl
  | _, _, _, _, .reg, .slet t u, θ, γ => by
      show Tree.bind (u.den γ) ((t.ssubst θ).den γ) =
        Tree.bind (Tree.bind (u.den γ) (t.den γ)) (θ.den γ)
      rw [proof_den_ssubst t θ γ, Tree.bind_assoc]
      rfl
  | Γ, _, _, _, _, .observe A P r, θ, γ => by
      show Tree.bind _ (fun a => (r.ssubst θ.wkG).den ((γ, a) : I.env (A :: Γ))) =
        Tree.bind (Tree.bind _ fun a => r.den ((γ, a) : I.env (A :: Γ))) (θ.den γ)
      rw [Tree.bind_assoc]
      refine congrArg _ (funext fun a => ?_)
      rw [proof_den_ssubst r θ.wkG (γ, a)]
      show Tree.bind (r.den ((γ, a) : I.env (A :: Γ))) (θ.wkG.den ((γ, a) : I.env (A :: Γ))) = _
      rw [den_wkG]
  | _, _, _, _, _, .fork P Q c r, θ, γ => by
      show Tree.bind (Tree.thrOp (S := I.sig) (Fml := T.Fml) .fork (P.at γ, Q.at γ))
          (fun b => match b with
            | .inl a => (r.ssubst θ.wk).den (γ, T.tidN.of a)
            | .inr _ => Tree.bind (c.den γ) fun _ => Tree.stopT) =
        Tree.bind (Tree.bind (Tree.thrOp (S := I.sig) (Fml := T.Fml) .fork (P.at γ, Q.at γ))
          fun b => match b with
            | .inl a => r.den (γ, T.tidN.of a)
            | .inr _ => Tree.bind (c.den γ) fun _ => Tree.stopT) (θ.den γ)
      rw [Tree.bind_assoc]
      congr 1
      funext b
      cases b with
      | inl a => exact ssubst_under r θ γ (T.tidN.of a) (proof_den_ssubst r θ.wk _)
      | inr _ =>
        show Tree.bind (c.den γ) (fun _ => Tree.stopT) =
          Tree.bind (Tree.bind (c.den γ) fun _ => Tree.stopT) (θ.den γ)
        rw [Tree.bind_assoc]
        exact congrArg _ (funext fun _ => (Tree.stopT_bind _).symm)
  | _, _, _, _, _, .join _ r, θ, γ => ssubst_seq _ r θ γ (proof_den_ssubst r θ γ)
  | _, _, _, _, _, .detach _ r, θ, γ => ssubst_seq _ r θ γ (proof_den_ssubst r θ γ)
  | _, _, _, _, _, .newlock R r, θ, γ =>
      ssubst_step (A := .base T.lck) (Tree.thrOp (S := I.sig) (Fml := T.Fml) .newlock (R.at γ))
        (fun ℓ : 𝔸 => T.lckN.of ℓ) r θ γ (proof_den_ssubst r θ.wk)
  | _, _, _, _, _, .acquire _ r, θ, γ => ssubst_seq _ r θ γ (proof_den_ssubst r θ γ)
  | _, _, _, _, _, .release _ r, θ, γ => ssubst_seq _ r θ γ (proof_den_ssubst r θ γ)
  | _, _, _, _, _, .destroy _ r, θ, γ => ssubst_seq _ r θ γ (proof_den_ssubst r θ γ)

end CTm

end Ref

end SSA.Designated
