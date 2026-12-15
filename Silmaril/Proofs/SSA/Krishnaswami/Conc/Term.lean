module

public import Silmaril.SSA.Krishnaswami.Conc.Term.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Term.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Tree

section Ops

variable {𝔸 : Type u} [DecidableEq 𝔸] {Fml : Type u} [Nominal 𝔸 Fml] {S : ActSig.{u}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {X : Type u}

theorem proof_smul_stopT [MulAction (FinPerm 𝔸) X] (π : FinPerm 𝔸) :
    π • (stopT : Tree (thrSigF 𝔸 Fml S).R X) = stopT := by
  unfold stopT
  refine (Tree.smul_bind π _ _).trans ?_
  exact congr (congrArg Tree.bind (smul_thrOp π .stop PUnit.unit))
    (funext fun e : PEmpty => e.elim)

end Ops

end Tree

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W}

namespace CTm

variable {T : ThrModel I}

/-- A step that returns a value, then a region: equivariance. -/
private theorem smul_step {Γ : Ctx S} {l : S.LTy} {A : S.Ty} {X : Type} [Nominal 𝔸 X]
    (π : FinPerm 𝔸) (r : CTm T (A :: Γ) l .reg) (γ : I.env Γ) (c c' : T.Tr X) (hc : π • c = c')
    (j : X → I.ty A) (hj : ∀ x, π • j (π⁻¹ • x) = j x)
    (ih : ∀ δ : I.env (A :: Γ), π • den r δ = den r (π • δ)) :
    π • Tree.bind c (fun x => den r (γ, j x)) = Tree.bind c' fun x => den r (π • γ, j x) := by
  rw [Tree.smul_bind, hc]
  congr 1
  funext x
  rw [ih]
  show den r (π • γ, π • j (π⁻¹ • x)) = _
  rw [hj]

/-- A thread node, then its continuation: equivariance. -/
private theorem smul_thr {X : Type} [Nominal 𝔸 X] (π : FinPerm 𝔸) (k : ThrKind.{0})
    (v v' : ThrKind.ArgF 𝔸 T.Fml k) (hv : π • v = v') (κ κ' : ThrKind.Ret 𝔸 k → T.Tr X)
    (hκ : ∀ b, π • κ (π⁻¹ • b) = κ' b) :
    π • Tree.bind (Tree.thrOp (S := I.sig) k v) κ = Tree.bind (Tree.thrOp (S := I.sig) k v') κ' :=
  (Tree.smul_bind π _ _).trans
    (congr (congrArg Tree.bind ((Tree.smul_thrOp π k v).trans (congrArg _ hv))) (funext hκ))

theorem proof_den_smul (π : FinPerm 𝔸) : {Γ : Ctx S} → {l : S.LTy} → {P : S.CTy} → (t : CTm T Γ l P) →
    (γ : I.env Γ) → CSemRel T π l P (t.den γ) (t.den (π • γ))
  | _, _, _, .stoup, _ => fun e => Tree.smul_ret π e
  | _, _, _, .fst t, γ => fun e => proof_den_smul π t γ (.inl e)
  | _, _, _, .snd t, γ => fun e => proof_den_smul π t γ (.inr e)
  | _, _, _, .pair t s, γ => fun e =>
      match e with
      | .inl e => proof_den_smul π t γ e
      | .inr e => proof_den_smul π s γ e
  | _, _, _, .top, _ => fun e => e.elim
  | _, _, _, .lam r, γ => fun a => proof_den_smul π r (γ, a)
  | _, _, _, .fix s t, γ => fun e => by
      simp only [den]
      rw [Tree.smul_bind, Tree.smul_dagger π (proof_den_smul π t γ) e]
      congr 1
      funext x
      have := proof_den_smul π s γ (π⁻¹ • x)
      rw [smul_inv_smul] at this
      exact this
  | _, _, _, .app t v, γ => by
      simp only [den]
      rw [I.val_smul]
      exact proof_den_smul π t γ _
  | _, _, _, .let_ v r, γ => by
      simp only [den]
      rw [I.val_smul]
      exact proof_den_smul π r (γ, I.val v γ)
  | _, _, _, .op f v r, γ => by
      simp only [den]
      refine smul_step π r γ _ _ ?_ id (fun x => smul_inv_smul π x) (proof_den_smul π r)
      rw [Tree.smul_thrF, I.smul_act, I.val_smul]
  | _, _, _, .letpair v r, γ => by
      simp only [den]
      rw [I.val_smul]
      exact proof_den_smul π r ((γ, (I.val v γ).1), (I.val v γ).2)
  | _, _, _, .case v r₁ r₂, γ => by
      simp only [den]
      rw [I.val_smul]
      cases h : I.val v γ with
      | inl a => exact proof_den_smul π r₁ (γ, a)
      | inr b => exact proof_den_smul π r₂ (γ, b)
  | _, _, _, .abort v, γ => (I.val v γ).elim
  | _, _, .lab _, .slet t u, γ => fun e => by
      simp only [den]
      rw [Tree.smul_bind, proof_den_smul π u γ e]
      congr 1
      funext x
      have := proof_den_smul π t γ (π⁻¹ • x)
      rw [smul_inv_smul] at this
      exact this
  | _, _, .reg, .slet t u, γ => by
      simp only [den]
      show π • Tree.bind _ _ = _
      have h : π • den u γ = den u (π • γ) := proof_den_smul π u γ
      rw [Tree.smul_bind, h]
      congr 1
      funext x
      have := proof_den_smul π t γ (π⁻¹ • x)
      rw [smul_inv_smul] at this
      exact this
  | _, _, _, .inhale A P r, γ => by
      simp only [den]
      refine smul_step π r γ _ _ ?_ id (fun x => smul_inv_smul π x) (proof_den_smul π r)
      rw [Tree.smul_thrF, I.smul_inhale, P.fam_smul]
  | _, _, _, .exhale A P r, γ => by
      simp only [den]
      refine smul_step π r γ _ _ ?_ id (fun x => smul_inv_smul π x) (proof_den_smul π r)
      rw [Tree.smul_thrF, I.smul_exhale, P.fam_smul]
  | _, _, _, .observe A P r, γ => by
      simp only [den]
      refine smul_step π r γ _ _ ?_ id (fun x => smul_inv_smul π x) (proof_den_smul π r)
      rw [Tree.smul_thrF, I.smul_observe, P.fam_smul]
  | _, _, _, .new r, γ => by
      simp only [den]
      refine smul_step π r γ _ _ ?_ (fun a : 𝔸 => I.ofName a) (fun a => ?_) (proof_den_smul π r)
      · rw [Tree.smul_thrF, I.smul_new]
      · rw [← I.ofName_smul]
        exact congrArg I.ofName (smul_inv_smul π a)
  | _, _, _, .fork P Q c r, γ => by
      simp only [den]
      refine smul_thr π .fork _ _ ?_ _ _ fun b => ?_
      · show ((π • P.at γ, π • Q.at γ) : T.Fml × T.Fml) = _
        rw [P.at_smul, Q.at_smul]
      · cases b with
        | inl a =>
          show π • den r (γ, T.tidN.of (π⁻¹ • a)) = den r (π • γ, T.tidN.of a)
          have := proof_den_smul π r (γ, T.tidN.of (π⁻¹ • a))
          rw [this]
          show den r (π • γ, π • T.tidN.of (π⁻¹ • a)) = _
          rw [← T.tidN.of_smul]
          exact congrArg (fun x => den r (π • γ, T.tidN.of x)) (smul_inv_smul π a)
        | inr u =>
          show π • Tree.bind (den c γ) (fun _ => Tree.stopT) = Tree.bind (den c (π • γ)) _
          have h : π • den c γ = den c (π • γ) := proof_den_smul π c γ
          rw [Tree.smul_bind, h]
          exact congrArg _ (funext fun _ => Tree.proof_smul_stopT π)
  | _, _, _, .join v r, γ => by
      simp only [den]
      refine smul_thr π .join _ _ ?_ _ _ fun _ => proof_den_smul π r γ
      show π (T.tidN.nm (I.val v γ)) = _
      rw [I.val_smul, T.tidN.nm_smul]
  | _, _, _, .detach v r, γ => by
      simp only [den]
      refine smul_thr π .detach _ _ ?_ _ _ fun _ => proof_den_smul π r γ
      show π (T.tidN.nm (I.val v γ)) = _
      rw [I.val_smul, T.tidN.nm_smul]
  | _, _, _, .newlock R r, γ => by
      simp only [den]
      have key : ∀ ℓ : 𝔸, π • den r (γ, T.lckN.of (π⁻¹ • ℓ)) = den r (π • γ, T.lckN.of ℓ) := by
        intro ℓ
        have := proof_den_smul π r (γ, T.lckN.of (π⁻¹ • ℓ))
        rw [this]
        show den r (π • γ, π • T.lckN.of (π⁻¹ • ℓ)) = _
        rw [← T.lckN.of_smul]
        exact congrArg (fun x => den r (π • γ, T.lckN.of x)) (smul_inv_smul π ℓ)
      exact smul_thr π .newlock _ _ (R.at_smul π γ).symm _ _ key
  | _, _, _, .acquire v r, γ => by
      simp only [den]
      refine smul_thr π .acquire _ _ ?_ _ _ fun _ => proof_den_smul π r γ
      show π (T.lckN.nm (I.val v γ)) = _
      rw [I.val_smul, T.lckN.nm_smul]
  | _, _, _, .release v r, γ => by
      simp only [den]
      refine smul_thr π .release _ _ ?_ _ _ fun _ => proof_den_smul π r γ
      show π (T.lckN.nm (I.val v γ)) = _
      rw [I.val_smul, T.lckN.nm_smul]
  | _, _, _, .destroy v r, γ => by
      simp only [den]
      refine smul_thr π .destroy _ _ ?_ _ _ fun _ => proof_den_smul π r γ
      show π (T.lckN.nm (I.val v γ)) = _
      rw [I.val_smul, T.lckN.nm_smul]

end CTm

end Ref

end SSA
