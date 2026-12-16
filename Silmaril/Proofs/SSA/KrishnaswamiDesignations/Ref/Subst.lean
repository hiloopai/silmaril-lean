module

public import Silmaril.SSA.KrishnaswamiDesignations.Ref.Subst.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Ref/Subst.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom

open scoped Pointwise

namespace Ref

-- `I♭` is the interpretation of a model `I` with a machine (`I.toInterpretation`).
local postfix:max "♭" => Model.toInterpretation

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {W : Type} [NomSepAlg 𝔸 W]

namespace Interpretation

variable (I : Interpretation 𝔸 𝒟 W)

theorem proof_substEnv_lift {Γ Δ : Ctx S} {A : S.Ty} (σ : Subst Γ Δ) (δ : I.env Δ) (a : I.ty A) :
    I.substEnv (σ.lift (A := A)) ((δ, a) : I.env (A :: Δ)) = (I.substEnv σ δ, a) :=
  I.env_ext fun B x => by
    rw [var_substEnv]
    cases x with
    | z =>
      show I.val (.var .z) ((δ, a) : I.env (A :: Δ)) = _
      rw [val_var]
      rfl
    | s x =>
      show I.val ((σ x).ren Ren.wk) ((δ, a) : I.env (A :: Δ)) = I.var x (I.substEnv σ δ)
      rw [I.val_ren, I.renEnv_wk, var_substEnv]

theorem proof_substEnv_wk {Γ : Ctx S} {A : S.Ty} (γ : I.env Γ) (a : I.ty A) :
    I.substEnv (Subst.wk (A := A)) ((γ, a) : I.env (A :: Γ)) = γ :=
  I.env_ext fun B x => by
    rw [var_substEnv]
    show I.val (.var (.s x)) ((γ, a) : I.env (A :: Γ)) = _
    rw [val_var]
    rfl

theorem proof_substEnv_wk₂ {Γ : Ctx S} {A B : S.Ty} (γ : I.env Γ) (a : I.ty A) (b : I.ty B) :
    I.substEnv (Subst.wk₂ (A := A) (B := B)) (((γ, a), b) : I.env (B :: A :: Γ)) = γ :=
  I.env_ext fun C x => by
    rw [var_substEnv]
    show I.val (.var (.s (.s x))) (((γ, a), b) : I.env (B :: A :: Γ)) = _
    rw [val_var]
    rfl

theorem proof_val_subst : {Γ Δ : Ctx S} → {A : S.Ty} → (v : Tm S .pure Γ A) → (σ : Subst Γ Δ) →
    (δ : I.env Δ) → I.val (v.subst σ) δ = I.val v (I.substEnv σ δ)
  | _, _, _, .var x, σ, δ => by
      simp only [Tm.subst, val, Tm.up_pure]
      exact (I.var_substEnv σ δ x).symm
  | _, _, _, .pop p v, σ, δ => by
      simp only [Tm.subst, val]
      rw [proof_val_subst v σ δ]
  | _, _, _, .let_ v w, σ, δ => by
      simp only [Tm.subst, val]
      rw [proof_val_subst v σ δ, proof_val_subst w σ.lift, proof_substEnv_lift]
  | _, _, _, .unit, _, _ => rfl
  | _, _, _, .pair v w, σ, δ => by
      simp only [Tm.subst, val]
      rw [proof_val_subst v σ δ, proof_val_subst w σ δ]
  | _, _, _, .letpair v w, σ, δ => by
      simp only [Tm.subst, val]
      rw [proof_val_subst v σ δ, proof_val_subst w σ.lift.lift, proof_substEnv_lift, proof_substEnv_lift]
  | _, _, _, .inl v, σ, δ => by
      simp only [Tm.subst, val]
      rw [proof_val_subst v σ δ]
  | _, _, _, .inr v, σ, δ => by
      simp only [Tm.subst, val]
      rw [proof_val_subst v σ δ]
  | _, _, _, .case v w₁ w₂, σ, δ => by
      simp only [Tm.subst, val]
      rw [proof_val_subst v σ δ]
      cases I.val v (I.substEnv σ δ) with
      | inl a => simp only; rw [proof_val_subst w₁ σ.lift, proof_substEnv_lift]
      | inr b => simp only; rw [proof_val_subst w₂ σ.lift, proof_substEnv_lift]
  | _, _, _, .abort v, σ, δ => (I.val v (I.substEnv σ δ)).elim

end Interpretation

variable {I : Interpretation 𝔸 𝒟 W}

namespace RTm

theorem proof_fam_substS {Γ Δ : Ctx S} {A : S.Ty} (P : Assn I (A :: Γ)) (σ : Subst Γ Δ)
    (δ : I.env Δ) : (P.substS σ.lift).fam δ = P.fam (I.substEnv σ δ) := by
  ext a : 2
  show P.sat (I.substEnv σ.lift (δ, a)) = P.sat (I.substEnv σ δ, a)
  rw [I.proof_substEnv_lift]

variable {I : Model 𝔸 𝒟 W}

theorem proof_den_subst : {Γ Δ : Ctx S} → {l : S.LTy} → {P : S.CTy} → (t : RTm I♭ Γ l P) →
    (σ : Subst Γ Δ) → (δ : I.env Δ) → (t.subst σ).den δ = t.den (I.substEnv σ δ)
  | _, _, _, _, .stoup, _, _ => rfl
  | _, _, _, _, .fst t, σ, δ => by
      simp only [subst, den]
      rw [proof_den_subst t σ δ]
  | _, _, _, _, .snd t, σ, δ => by
      simp only [subst, den]
      rw [proof_den_subst t σ δ]
  | _, _, _, _, .pair t s, σ, δ => by
      simp only [subst, den]
      rw [proof_den_subst t σ δ, proof_den_subst s σ δ]
  | _, _, _, _, .top, _, _ => rfl
  | _, _, _, _, .lam r, σ, δ => by
      simp only [subst, den]
      funext a
      rw [proof_den_subst r σ.lift, I.proof_substEnv_lift]
  | _, _, _, _, .fix s t, σ, δ => by
      simp only [subst, den]
      rw [proof_den_subst t σ δ, proof_den_subst s σ δ]
  | _, _, _, _, .app t v, σ, δ => by
      simp only [subst, den]
      rw [proof_den_subst t σ δ, I.proof_val_subst]
  | _, _, _, _, .let_ v r, σ, δ => by
      simp only [subst, den]
      rw [proof_den_subst r σ.lift, I.proof_val_subst, I.proof_substEnv_lift]
  | _, _, _, _, .op f v r, σ, δ => by
      simp only [subst, den]
      rw [I.proof_val_subst]
      congr 1
      funext a
      rw [proof_den_subst r σ.lift, I.proof_substEnv_lift]
  | _, _, _, _, .letpair v r, σ, δ => by
      simp only [subst, den]
      rw [proof_den_subst r σ.lift.lift, I.proof_val_subst, I.proof_substEnv_lift, I.proof_substEnv_lift]
  | _, _, _, _, .case v r₁ r₂, σ, δ => by
      simp only [subst, den]
      rw [I.proof_val_subst]
      cases I.val v (I.substEnv σ δ) with
      | inl a => simp only; rw [proof_den_subst r₁ σ.lift, I.proof_substEnv_lift]
      | inr b => simp only; rw [proof_den_subst r₂ σ.lift, I.proof_substEnv_lift]
  | _, _, _, _, .abort v, σ, δ => (I.val v (I.substEnv σ δ)).elim
  | _, _, _, .lab _, .slet t u, σ, δ => by
      simp only [subst, den]
      rw [proof_den_subst t σ δ, proof_den_subst u σ δ]
  | _, _, _, .reg, .slet t u, σ, δ => by
      simp only [subst, den]
      rw [proof_den_subst t σ δ, proof_den_subst u σ δ]
  | _, _, _, _, .inhale A P r, σ, δ => by
      simp only [subst, den]
      rw [proof_fam_substS]
      congr 1
      funext a
      rw [proof_den_subst r σ.lift, I.proof_substEnv_lift]
  | _, _, _, _, .exhale A P r, σ, δ => by
      simp only [subst, den]
      rw [proof_fam_substS]
      congr 1
      funext a
      rw [proof_den_subst r σ.lift, I.proof_substEnv_lift]
  | _, _, _, _, .observe A P r, σ, δ => by
      simp only [subst, den]
      rw [proof_fam_substS]
      congr 1
      funext a
      rw [proof_den_subst r σ.lift, I.proof_substEnv_lift]
  | _, _, _, _, .new r, σ, δ => by
      simp only [subst, den]
      congr 1
      funext a
      rw [proof_den_subst r σ.lift, I.proof_substEnv_lift]
  | _, _, _, _, .par r₁ r₂ r, σ, δ => by
      simp only [subst, den]
      rw [proof_den_subst r₁ σ δ, proof_den_subst r₂ σ δ]
      congr 1
      funext p
      rw [proof_den_subst r σ.lift.lift, I.proof_substEnv_lift, I.proof_substEnv_lift]

theorem proof_den_ssubst : {Γ : Ctx S} → {l₀ l : S.LTy} → {P : S.CTy} → (u : RTm I♭ Γ l P) →
    (θ : RTm I♭ Γ l₀ (.lab l)) → (γ : I.env Γ) → (u.ssubst θ).den γ = (RTm.slet θ u).den γ
  | _, _, _, _, .stoup, θ, γ => by
      funext e
      show θ.den γ e = Tree.bind (Tree.ret e) (θ.den γ)
      rw [Tree.ret_bind]
  | _, _, _, _, .fst t, θ, γ => by
      funext e
      show (t.ssubst θ).den γ (.inl e) = _
      rw [proof_den_ssubst t θ γ]
      rfl
  | _, _, _, _, .snd t, θ, γ => by
      funext e
      show (t.ssubst θ).den γ (.inr e) = _
      rw [proof_den_ssubst t θ γ]
      rfl
  | _, _, _, _, .pair t s, θ, γ => by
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
  | _, _, _, _, .top, _, _ => by
      funext e
      exact e.elim
  | _, _, _, _, .lam r, θ, γ => by
      funext a
      show (r.ssubst θ.wk).den (γ, a) = Tree.bind (r.den (γ, a)) (θ.den γ)
      rw [proof_den_ssubst r θ.wk (γ, a)]
      show Tree.bind (r.den (γ, a)) (θ.wk.den (γ, a)) = _
      rw [den_wk]
  | _, _, _, _, .fix s t, θ, γ => by
      funext e
      show Tree.bind (Tree.dagger (t.den γ) e) ((s.ssubst θ).den γ) =
        Tree.bind (Tree.bind (Tree.dagger (t.den γ) e) (s.den γ)) (θ.den γ)
      rw [proof_den_ssubst s θ γ, Tree.bind_assoc]
      rfl
  | _, _, _, _, .app t v, θ, γ => by
      show (t.ssubst θ).den γ (I.val v γ) = _
      rw [proof_den_ssubst t θ γ]
      rfl
  | _, _, _, _, .let_ v r, θ, γ => by
      show (r.ssubst θ.wk).den (γ, I.val v γ) = Tree.bind (r.den (γ, I.val v γ)) (θ.den γ)
      rw [proof_den_ssubst r θ.wk (γ, I.val v γ)]
      show Tree.bind (r.den (γ, I.val v γ)) (θ.wk.den (γ, I.val v γ)) = _
      rw [den_wk]
  | _, _, _, _, .op f v r, θ, γ => by
      show Tree.bind (I.act f (I.val v γ)) (fun a => (r.ssubst θ.wk).den (γ, a)) =
        Tree.bind (Tree.bind (I.act f (I.val v γ)) fun a => r.den (γ, a)) (θ.den γ)
      rw [Tree.bind_assoc]
      congr 1
      funext a
      rw [proof_den_ssubst r θ.wk (γ, a)]
      show Tree.bind (r.den (γ, a)) (θ.wk.den (γ, a)) = _
      rw [den_wk]
  | _, _, _, _, .letpair v r, θ, γ => by
      show (r.ssubst θ.wk.wk).den ((γ, (I.val v γ).1), (I.val v γ).2) =
        Tree.bind (r.den ((γ, (I.val v γ).1), (I.val v γ).2)) (θ.den γ)
      rw [proof_den_ssubst r θ.wk.wk _]
      show Tree.bind (r.den ((γ, (I.val v γ).1), (I.val v γ).2))
        (θ.wk.wk.den ((γ, (I.val v γ).1), (I.val v γ).2)) = _
      rw [den_wk, den_wk]
  | _, _, _, _, .case v r₁ r₂, θ, γ => by
      simp only [ssubst, den]
      cases I.val v γ with
      | inl a =>
        simp only
        rw [proof_den_ssubst r₁ θ.wk (γ, a)]
        show Tree.bind (r₁.den (γ, a)) (θ.wk.den (γ, a)) = _
        rw [den_wk]
      | inr b =>
        simp only
        rw [proof_den_ssubst r₂ θ.wk (γ, b)]
        show Tree.bind (r₂.den (γ, b)) (θ.wk.den (γ, b)) = _
        rw [den_wk]
  | _, _, _, _, .abort v, _, γ => (I.val v γ).elim
  | _, _, _, .lab _, .slet t u, θ, γ => by
      funext e
      show Tree.bind (u.den γ e) ((t.ssubst θ).den γ) =
        Tree.bind (Tree.bind (u.den γ e) (t.den γ)) (θ.den γ)
      rw [proof_den_ssubst t θ γ, Tree.bind_assoc]
      rfl
  | _, _, _, .reg, .slet t u, θ, γ => by
      show Tree.bind (u.den γ) ((t.ssubst θ).den γ) =
        Tree.bind (Tree.bind (u.den γ) (t.den γ)) (θ.den γ)
      rw [proof_den_ssubst t θ γ, Tree.bind_assoc]
      rfl
  | _, _, _, _, .inhale A P r, θ, γ => by
      show Tree.bind (I.inhale A (P.fam γ)) (fun a => (r.ssubst θ.wk).den (γ, a)) =
        Tree.bind (Tree.bind (I.inhale A (P.fam γ)) fun a => r.den (γ, a)) (θ.den γ)
      rw [Tree.bind_assoc]
      congr 1
      funext a
      rw [proof_den_ssubst r θ.wk (γ, a)]
      show Tree.bind (r.den (γ, a)) (θ.wk.den (γ, a)) = _
      rw [den_wk]
  | _, _, _, _, .exhale A P r, θ, γ => by
      show Tree.bind (I.exhale A (P.fam γ)) (fun a => (r.ssubst θ.wk).den (γ, a)) =
        Tree.bind (Tree.bind (I.exhale A (P.fam γ)) fun a => r.den (γ, a)) (θ.den γ)
      rw [Tree.bind_assoc]
      congr 1
      funext a
      rw [proof_den_ssubst r θ.wk (γ, a)]
      show Tree.bind (r.den (γ, a)) (θ.wk.den (γ, a)) = _
      rw [den_wk]
  | _, _, _, _, .observe A P r, θ, γ => by
      show Tree.bind (I.observe A (P.fam γ)) (fun a => (r.ssubst θ.wk).den (γ, a)) =
        Tree.bind (Tree.bind (I.observe A (P.fam γ)) fun a => r.den (γ, a)) (θ.den γ)
      rw [Tree.bind_assoc]
      congr 1
      funext a
      rw [proof_den_ssubst r θ.wk (γ, a)]
      show Tree.bind (r.den (γ, a)) (θ.wk.den (γ, a)) = _
      rw [den_wk]
  | _, _, _, _, .new r, θ, γ => by
      show Tree.bind I.new (fun x => (r.ssubst θ.wk).den (γ, I.ofName x)) =
        Tree.bind (Tree.bind I.new fun x => r.den (γ, I.ofName x)) (θ.den γ)
      rw [Tree.bind_assoc]
      congr 1
      funext a
      have key : ∀ δ : I.env (.base I.loc :: _), δ = (γ, I.ofName a) →
          (r.ssubst θ.wk).den δ = Tree.bind (r.den δ) (θ.den γ) := by
        rintro δ rfl
        rw [proof_den_ssubst r θ.wk]
        show Tree.bind (r.den _) (θ.wk.den _) = _
        rw [den_wk]
      exact key _ rfl
  | _, _, _, _, .par r₁ r₂ r, θ, γ => by
      show Tree.bind (I.sch.inter (r₁.den γ) (r₂.den γ))
          (fun p => (r.ssubst θ.wk.wk).den ((γ, p.1), p.2)) =
        Tree.bind (Tree.bind (I.sch.inter (r₁.den γ) (r₂.den γ))
          fun p => r.den ((γ, p.1), p.2)) (θ.den γ)
      rw [Tree.bind_assoc]
      congr 1
      funext p
      rw [proof_den_ssubst r θ.wk.wk _]
      show Tree.bind (r.den ((γ, p.1), p.2)) (θ.wk.wk.den ((γ, p.1), p.2)) = _
      rw [den_wk, den_wk]

end RTm

end Ref

end SSA.Designated
