module

public import Silmaril.SSA.ContextHoles.Defs

/-!
# Interpretation, renaming and permutation of context trees

Adapts Neel Krishnaswami’s *ssa-v2*, `Conc/Term.lean` and `Conc/Ren.lean`
to arbitrary equivariant region fillings.
See `docs/ssa/guides/ssa-context-holes.md` for the source pin and scope.
-/

public section

namespace SSA.Ref.ContextHoles

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ₀ : Ctx S} {l₀ : S.LTy}

namespace Proofs
open CTm

variable {Γ Δ : Ctx S} {l : S.LTy} {p : S.CTy}

theorem eval_plug (C : CCtx T Γ₀ l₀ Γ l p) (t : CTm T Γ₀ l₀ .reg) :
    eval t.den C = (C.plug t).den := by
  funext γ
  induction C
  case sletL C u ih => cases ‹S.CTy› <;> simp only [eval, CCtx.plug, CTm.den, ih]
  case sletR t C ih => cases ‹S.CTy› <;> simp only [eval, CCtx.plug, CTm.den, ih]
  all_goals simp only [eval, CCtx.plug, CTm.den, *]
  all_goals rfl

theorem eval_ren (C : CCtx T Γ₀ l₀ Γ l p) (r : I.env Γ₀ → T.Tr (I.lab l₀))
    (ρ : Ren Γ Δ) (δ : I.env Δ) :
    eval (fun z => r (I.renEnv (C.renHole ρ) z)) (C.ren ρ) δ =
      eval r C (I.renEnv ρ δ) := by
  induction C generalizing Δ
  case sletL C u ih =>
    cases ‹S.CTy› <;> dsimp only [CCtx.renCtx, CCtx.ren, CCtx.renHole, eval] <;>
      simp only [CTm.den_ren, ih]
  case sletR t C ih =>
    cases ‹S.CTy› <;> dsimp only [CCtx.renCtx, CCtx.ren, CCtx.renHole, eval] <;>
      simp only [CTm.den_ren, ih]
  all_goals dsimp only [CCtx.renCtx, CCtx.ren, CCtx.renHole, eval]
  all_goals simp only [CTm.den_ren, I.val_ren, FmlIn.ren_at,
    RTm.fam_ren, I.renEnv_lift, *]

private theorem smul_step {Γ : Ctx S} {l : S.LTy} {A : S.Ty} {X : Type} [Nominal 𝔸 X]
    (π : FinPerm 𝔸) (r : I.env (A :: Γ) → T.Tr (I.lab l)) (γ : I.env Γ) (c c' : T.Tr X) (hc : π • c = c')
    (j : X → I.ty A) (hj : ∀ x, π • j (π⁻¹ • x) = j x)
    (ih : ∀ δ : I.env (A :: Γ), π • r δ = r (π • δ)) :
    π • Tree.bind c (fun x => r (γ, j x)) = Tree.bind c' fun x => r (π • γ, j x) := by
  rw [Tree.smul_bind, hc]
  congr 1
  funext x
  rw [ih]
  show r (π • γ, π • j (π⁻¹ • x)) = _
  rw [hj]

/-- A thread node, then its continuation: equivariance. -/
private theorem smul_thr {X : Type} [Nominal 𝔸 X] (π : FinPerm 𝔸) (k : ThrKind.{0})
    (v v' : ThrKind.ArgF 𝔸 T.Fml k) (hv : π • v = v') (κ κ' : ThrKind.Ret 𝔸 k → T.Tr X)
    (hκ : ∀ b, π • κ (π⁻¹ • b) = κ' b) :
    π • Tree.bind (Tree.thrOp (S := I.sig) k v) κ = Tree.bind (Tree.thrOp (S := I.sig) k v') κ' :=
  (Tree.smul_bind π _ _).trans
    (congr (congrArg Tree.bind ((Tree.smul_thrOp π k v).trans (congrArg _ hv))) (funext hκ))

theorem eval_smul (w : Filling T Γ₀ l₀) (π : FinPerm 𝔸) :
    {Γ : Ctx S} → {l : S.LTy} → {p : S.CTy} → (C : CCtx T Γ₀ l₀ Γ l p) →
    (γ : I.env Γ) → CSemRel T π l p (eval w.run C γ) (eval w.run C (π • γ))
  | _, _, _, .hole, γ => w.equivar π γ
  | _, _, _, .fst C, γ => fun e => eval_smul w π C γ (.inl e)
  | _, _, _, .snd C, γ => fun e => eval_smul w π C γ (.inr e)
  | _, _, _, .pairL C s, γ => fun e =>
      match e with
      | .inl e => eval_smul w π C γ e
      | .inr e => den_smul π s γ e
  | _, _, _, .pairR t C, γ => fun e =>
      match e with
      | .inl e => den_smul π t γ e
      | .inr e => eval_smul w π C γ e
  | _, _, _, .lam C, γ => fun a => eval_smul w π C (γ, a)
  | _, _, _, .fixL C t, γ => fun e => by
      simp only [eval]
      rw [Tree.smul_bind, Tree.smul_dagger π (den_smul π t γ) e]
      congr 1
      funext x
      have := eval_smul w π C γ (π⁻¹ • x)
      rw [smul_inv_smul] at this
      exact this
  | _, _, _, .fixR s C, γ => fun e => by
      simp only [eval]
      rw [Tree.smul_bind, Tree.smul_dagger π (eval_smul w π C γ) e]
      congr 1
      funext x
      have := den_smul π s γ (π⁻¹ • x)
      rw [smul_inv_smul] at this
      exact this
  | _, _, _, .app C v, γ => by
      simp only [eval]
      rw [I.val_smul]
      exact eval_smul w π C γ _
  | _, _, _, .let_ v C, γ => by
      simp only [eval]
      rw [I.val_smul]
      exact eval_smul w π C (γ, I.val v γ)
  | _, _, _, .op f v C, γ => by
      simp only [eval]
      refine smul_step π (eval w.run C) γ _ _ ?_ id (fun x => smul_inv_smul π x) (eval_smul w π C)
      rw [Tree.smul_thrF, I.smul_act, I.val_smul]
  | _, _, _, .letpair v C, γ => by
      simp only [eval]
      rw [I.val_smul]
      exact eval_smul w π C ((γ, (I.val v γ).1), (I.val v γ).2)
  | _, _, _, .caseL v C r₂, γ => by
      simp only [eval]
      rw [I.val_smul]
      cases h : I.val v γ with
      | inl a => exact eval_smul w π C (γ, a)
      | inr b => exact den_smul π r₂ (γ, b)
  | _, _, _, .caseR v r₁ C, γ => by
      simp only [eval]
      rw [I.val_smul]
      cases h : I.val v γ with
      | inl a => exact den_smul π r₁ (γ, a)
      | inr b => exact eval_smul w π C (γ, b)
  | _, _, .lab _, .sletL C u, γ => fun e => by
      simp only [eval]
      rw [Tree.smul_bind, den_smul π u γ e]
      congr 1
      funext x
      have := eval_smul w π C γ (π⁻¹ • x)
      rw [smul_inv_smul] at this
      exact this
  | _, _, .lab _, .sletR t C, γ => fun e => by
      simp only [eval]
      rw [Tree.smul_bind, eval_smul w π C γ e]
      congr 1
      funext x
      have := den_smul π t γ (π⁻¹ • x)
      rw [smul_inv_smul] at this
      exact this
  | _, _, .reg, .sletL C u, γ => by
      simp only [eval]
      show π • Tree.bind _ _ = _
      have h : π • den u γ = den u (π • γ) := den_smul π u γ
      rw [Tree.smul_bind, h]
      congr 1
      funext x
      have := eval_smul w π C γ (π⁻¹ • x)
      rw [smul_inv_smul] at this
      exact this
  | _, _, .reg, .sletR t C, γ => by
      simp only [eval]
      show π • Tree.bind _ _ = _
      have h : π • eval w.run C γ = eval w.run C (π • γ) := eval_smul w π C γ
      rw [Tree.smul_bind, h]
      congr 1
      funext x
      have := den_smul π t γ (π⁻¹ • x)
      rw [smul_inv_smul] at this
      exact this
  | _, _, _, .inhale A P C, γ => by
      simp only [eval]
      refine smul_step π (eval w.run C) γ _ _ ?_ id (fun x => smul_inv_smul π x) (eval_smul w π C)
      rw [Tree.smul_thrF, I.smul_inhale, P.fam_smul]
  | _, _, _, .exhale A P C, γ => by
      simp only [eval]
      refine smul_step π (eval w.run C) γ _ _ ?_ id (fun x => smul_inv_smul π x) (eval_smul w π C)
      rw [Tree.smul_thrF, I.smul_exhale, P.fam_smul]
  | _, _, _, .observe A P C, γ => by
      simp only [eval]
      refine smul_step π (eval w.run C) γ _ _ ?_ id (fun x => smul_inv_smul π x) (eval_smul w π C)
      rw [Tree.smul_thrF, I.smul_observe, P.fam_smul]
  | _, _, _, .new C, γ => by
      simp only [eval]
      refine smul_step π (eval w.run C) γ _ _ ?_ (fun a : 𝔸 => I.ofName a) (fun a => ?_) (eval_smul w π C)
      · rw [Tree.smul_thrF, I.smul_new]
      · rw [← I.ofName_smul]
        exact congrArg I.ofName (smul_inv_smul π a)
  | _, _, _, .forkL P Q C r, γ => by
      simp only [eval]
      refine smul_thr π .fork _ _ ?_ _ _ fun b => ?_
      · show ((π • P.at γ, π • Q.at γ) : T.Fml × T.Fml) = _
        rw [P.at_smul, Q.at_smul]
      · cases b with
        | inl a =>
          show π • den r (γ, T.tidN.of (π⁻¹ • a)) = den r (π • γ, T.tidN.of a)
          have := den_smul π r (γ, T.tidN.of (π⁻¹ • a))
          rw [this]
          show den r (π • γ, π • T.tidN.of (π⁻¹ • a)) = _
          rw [← T.tidN.of_smul]
          exact congrArg (fun x => den r (π • γ, T.tidN.of x)) (smul_inv_smul π a)
        | inr u =>
          show π • Tree.bind (eval w.run C γ) (fun _ => Tree.stopT) = Tree.bind (eval w.run C (π • γ)) _
          have h : π • eval w.run C γ = eval w.run C (π • γ) := eval_smul w π C γ
          rw [Tree.smul_bind, h]
          exact congrArg _ (funext fun _ => Tree.smul_stopT π)
  | _, _, _, .forkR P Q c C, γ => by
      simp only [eval]
      refine smul_thr π .fork _ _ ?_ _ _ fun b => ?_
      · show ((π • P.at γ, π • Q.at γ) : T.Fml × T.Fml) = _
        rw [P.at_smul, Q.at_smul]
      · cases b with
        | inl a =>
          show π • eval w.run C (γ, T.tidN.of (π⁻¹ • a)) = eval w.run C (π • γ, T.tidN.of a)
          have := eval_smul w π C (γ, T.tidN.of (π⁻¹ • a))
          rw [this]
          show eval w.run C (π • γ, π • T.tidN.of (π⁻¹ • a)) = _
          rw [← T.tidN.of_smul]
          exact congrArg (fun x => eval w.run C (π • γ, T.tidN.of x)) (smul_inv_smul π a)
        | inr u =>
          show π • Tree.bind (den c γ) (fun _ => Tree.stopT) = Tree.bind (den c (π • γ)) _
          have h : π • den c γ = den c (π • γ) := den_smul π c γ
          rw [Tree.smul_bind, h]
          exact congrArg _ (funext fun _ => Tree.smul_stopT π)
  | _, _, _, .join v C, γ => by
      simp only [eval]
      refine smul_thr π .join _ _ ?_ _ _ fun _ => eval_smul w π C γ
      show π (T.tidN.nm (I.val v γ)) = _
      rw [I.val_smul, T.tidN.nm_smul]
  | _, _, _, .detach v C, γ => by
      simp only [eval]
      refine smul_thr π .detach _ _ ?_ _ _ fun _ => eval_smul w π C γ
      show π (T.tidN.nm (I.val v γ)) = _
      rw [I.val_smul, T.tidN.nm_smul]
  | _, _, _, .newlock R C, γ => by
      simp only [eval]
      have key : ∀ ℓ : 𝔸, π • eval w.run C (γ, T.lckN.of (π⁻¹ • ℓ)) =
          eval w.run C (π • γ, T.lckN.of ℓ) := by
        intro ℓ
        have := eval_smul w π C (γ, T.lckN.of (π⁻¹ • ℓ))
        rw [this]
        show eval w.run C (π • γ, π • T.lckN.of (π⁻¹ • ℓ)) = _
        rw [← T.lckN.of_smul]
        exact congrArg (fun x => eval w.run C (π • γ, T.lckN.of x)) (smul_inv_smul π ℓ)
      exact smul_thr π .newlock _ _ (R.at_smul π γ).symm _ _ key
  | _, _, _, .acquire v C, γ => by
      simp only [eval]
      refine smul_thr π .acquire _ _ ?_ _ _ fun _ => eval_smul w π C γ
      show π (T.lckN.nm (I.val v γ)) = _
      rw [I.val_smul, T.lckN.nm_smul]
  | _, _, _, .release v C, γ => by
      simp only [eval]
      refine smul_thr π .release _ _ ?_ _ _ fun _ => eval_smul w π C γ
      show π (T.lckN.nm (I.val v γ)) = _
      rw [I.val_smul, T.lckN.nm_smul]
  | _, _, _, .destroy v C, γ => by
      simp only [eval]
      refine smul_thr π .destroy _ _ ?_ _ _ fun _ => eval_smul w π C γ
      show π (T.lckN.nm (I.val v γ)) = _
      rw [I.val_smul, T.lckN.nm_smul]

theorem supports_eval (w : Filling T Γ₀ l₀) (C : CCtx T Γ₀ l₀ Γ l .reg) (γ : I.env Γ) :
    Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) (eval w.run C γ) := fun π hπ => by
  have h : π • eval w.run C γ = eval w.run C (π • γ) := eval_smul w π C γ
  rw [h, smul_eq_of_fixes_supp hπ]

theorem funSupports_eval {k : S.LTy} (w : Filling T Γ₀ l₀) (C : CCtx T Γ₀ l₀ Γ l (.lab k))
    (γ : I.env Γ) : FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) (eval w.run C γ) :=
  fun π hπ e => by
    have h := eval_smul w π C γ e
    rw [smul_eq_of_fixes_supp hπ] at h
    exact h

end Proofs
end SSA.Ref.ContextHoles
