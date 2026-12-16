module

public import Silmaril.SSA.PowersetStructural.Defs

/-! # Pulling back a single finite derivation

New proofs of S2 and S3 for Neel Krishnaswami's *ssa-v2*. The
unconditional reductions use his λ_lab substitution identities.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace Silmaril.SSA.PowersetStructural.Proofs

open _root_.SSA AssertionPowerset PowersetC1.Finite PowersetNormal PowersetFrame

universe u
variable {H : Type} [SepAlg H] {S : Sig} {C : Spec H S} {I : Type u}
    {Γ Δ Θ : Ctx S} {L M : S.LTy} {P : S.CTy} {A B : S.Ty}
    {t s : LTm S Γ L P} {U : Pred C I Γ P} {Q : Pred C I Γ (.lab L)}
    {Ax : Leaves.{u} C}

theorem pull_id (U : Pred C I Γ P) : pull (.id Γ) U = U := by
  unfold pull
  rw [Interp.subst_id]
  rfl

private theorem val (σ : Subst Γ Δ) (v : Tm S .pure Γ A) (δ : C.Env Δ) :
    C.interp.interpP (v.subst σ) δ = C.interp.interpP v (C.interp.subst σ δ) := by
  rw [Interp.interpP_subst]
  rfl

private theorem env_comp (σ : Subst Γ Δ) (τ : Subst Δ Θ) (δ : C.Env Θ) :
    C.interp.subst (σ.comp τ) δ = C.interp.subst σ (C.interp.subst τ δ) := by
  induction Γ with
  | nil => rfl
  | cons A Γ ih => exact Prod.ext (ih (fun _ x => σ (.s x))) (val τ (σ .z) δ)

theorem pull_comp (σ : Subst Γ Δ) (τ : Subst Δ Θ) (U : Pred C I Γ P) :
    pull (σ.comp τ) U = pull τ (pull σ U) := by
  funext i δ
  exact congrArg (U i) (env_comp σ τ δ)

private theorem env_ofRen (ρ : Ren Γ Δ) (δ : C.Env Δ) :
    C.interp.subst (.ofRen ρ) δ = C.interp.ren ρ δ := by
  induction Γ with
  | nil => rfl
  | cons A Γ ih =>
    refine Prod.ext (ih (fun _ x => ρ (.s x))) ?_
    change C.interp.interpP (.var (ρ .z)) δ = C.interp.var (ρ .z) δ
    simp [Interp.interpP]

theorem pull_ofRen (ρ : Ren Γ Δ) (U : Pred C I Γ P) :
    pull (.ofRen ρ) U = fun i δ => U i (C.interp.ren ρ δ) := by
  funext i δ
  exact congrArg (U i) (env_ofRen ρ δ)

theorem pull_wk (U : Pred C I Γ P) : pull (.wk (A := A)) U = extend U := by
  unfold pull
  rw [Interp.subst_wk]
  rfl

theorem pull_one (v : Tm S .pure Γ A) (U : Pred C I (A :: Γ) P) :
    pull ((Subst.id Γ).cons v) U = fun i γ => U i (γ, C.interp.interpP v γ) := by
  unfold pull
  rw [Interp.subst_cons, Interp.subst_id]
  rfl

theorem pull_lift (σ : Subst Γ Δ) (U : Pred C I (A :: Γ) P) :
    pull σ.lift U = fun i δ => U i (C.interp.subst σ δ.1, δ.2) := by
  unfold pull
  rw [Interp.subst_lift]
  rfl

private theorem extend_eq (σ : Subst Γ Δ) (U : Pred C I Γ P) :
    pull (σ.lift (A := A)) (extend U) = extend (pull σ U) := by
  rw [pull_lift]
  rfl

private theorem value_eq (σ : Subst Γ Δ) {v w : Tm S .pure Γ A}
    (h : C.interp.interpP v = C.interp.interpP w) :
    C.interp.interpP (v.subst σ) = C.interp.interpP (w.subst σ) := by
  rw [Interp.interpP_subst, Interp.interpP_subst, h]

private theorem test_eq (σ : Subst Γ Δ) (W : Pred C I Γ .reg) (v : Tm S .pure Γ A)
    (g : C.impl.ty B → C.impl.ty A) :
    pull σ.lift (restrict W (fun γ x => C.interp.interpP v γ = g x)) =
      restrict (pull σ W) (fun δ x => C.interp.interpP (v.subst σ) δ = g x) := by
  rw [pull_lift]
  unfold restrict
  simp only [val]
  rfl

private theorem pair_eq (σ : Subst Γ Δ) (W : Pred C I Γ .reg) (v : Tm S .pure Γ (.prod A B)) :
    pull σ.lift.lift (splitPair W v) = splitPair (pull σ W) (v.subst σ) := by
  unfold pull splitPair
  rw [Interp.subst_lift, Interp.subst_lift, Interp.interpP_subst]
  rfl

-- Reindex a dependent instruction witness. The result and the
-- old frame are untouched. The ghost type can depend on the argument.
theorem witness_subst (σ : Subst Γ Δ) {f : S.EOp} {v : Tm S .pure Γ (S.esrc f)}
    (a : Witness C I f v) :
    ∃ b : Witness C I f (v.subst σ), b.pre = pull σ a.pre ∧ b.post = pull σ.lift a.post := by
  have aux (p q : C.Env Δ → C.impl.ty (S.esrc f)) (h : p = q)
      (e : ∀ (_ : I) δ, (C.contract f (p δ)).Ghost) :
      ∃ e' : ∀ (_ : I) δ, (C.contract f (q δ)).Ghost,
        (∀ i δ, (C.contract f _).pre (e' i δ) = (C.contract f _).pre (e i δ)) ∧
        (∀ i δ, (C.contract f _).post (e' i δ) = (C.contract f _).post (e i δ)) := by
    subst q
    exact ⟨e, fun _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨e, pre, post⟩ := aux (fun δ => C.interp.interpP v (C.interp.subst σ δ))
    (fun δ => C.interp.interpP (v.subst σ) δ) (funext (fun δ => (val σ v δ).symm))
    (fun i δ => a.ghost i (C.interp.subst σ δ))
  refine ⟨⟨e, fun i δ => a.frame i (C.interp.subst σ δ)⟩, ?_, ?_⟩
  · funext i δ x
    exact congrArg (fun W => SepAlg.star W _) (pre i δ)
  · rw [pull_lift]
    funext i δ x
    exact congrArg (fun W => SepAlg.star (W δ.2) _) (post i δ.1)

-- Specialize the unconditional cases of Krishnaswami's LEqv.subst
-- (Lab/Derived) to one Plain step, without extending the leaf set.
theorem plain_subst (σ : Subst Γ Δ) (p : Spec.Plain t s) : Spec.Plain (t.subst σ) (s.subst σ) := by
  cases p <;>
    simp only [LTm.subst, LTm.subst_subst₁, LTm.subst_subst₂, LTm.subst_substTop,
      LTm.subst_subst_pair, LTm.wk_subst_lift, LTm.subst_ssubst, Tm.subst, Subst.lift, Tm.up] <;>
    constructor

-- No uniform ghost sorts or a frame-elimination theorem are required
-- to transport the original finite derivations.
theorem typing_subst (σ : Subst Γ Δ) (d : Typing C t U Q) :
    Typing C (t.subst σ) (pull σ U) (pull σ Q) := by
  induction d generalizing Δ with
  | stoup => exact .stoup _
  | top => exact .top _ _
  | fst _ ih => exact .fst (ih σ)
  | snd _ ih => exact .snd (ih σ)
  | pair _ _ a b => exact .pair (a σ) (b σ)
  | lam _ ih =>
    have h := ih σ.lift
    rw [extend_eq, pull_lift] at h
    exact .lam h
  | app v _ ih =>
    have h := Typing.app (v.subst σ) (ih σ)
    rw [Interp.interpP_subst] at h
    exact h
  | @let_ I Γ L A W R v r _ ih =>
    have h := ih σ.lift
    rw [extend_eq, test_eq σ W v (fun x => x)] at h
    exact .let_ _ h
  | letpair v _ ih =>
    have h := ih σ.lift.lift
    rw [extend_eq, extend_eq, pair_eq] at h
    exact .letpair _ h
  | @case I Γ L A B W R v r s _ _ a b =>
    have h := a σ.lift
    have g := b σ.lift
    rw [extend_eq, test_eq σ W v Sum.inl] at h
    rw [extend_eq, test_eq σ W v Sum.inr] at g
    exact .case _ h g
  | abort v => exact .abort _
  | op a _ ih =>
    obtain ⟨b, pre, post⟩ := witness_subst σ a
    have h := ih σ.lift
    rw [extend_eq, ← post] at h
    rw [← pre]
    exact .op b h
  | slet _ _ a b => exact .slet (a σ) (b σ)
  | fix _ _ a b => exact .fix (a σ) (b σ)
  | conseq _ h g ih => exact .conseq (ih σ) (fun i δ => h i _) (fun i δ => g i _)
  | union _ _ a b => exact .union (a σ) (b σ)
  | @existsGhost _ _ _ _ _ _ _ R _ ih => exact .existsGhost (Q := pull σ R) (ih σ)
  | existsData _ ih =>
    have h := ih σ.lift
    rw [LTm.wk_subst_lift, extend_eq, pull_lift] at h
    exact .existsData h
  | empty => exact .empty ..
  | frame F _ ih => exact .frame (fun i δ => F i (C.interp.subst σ δ)) (ih σ)

theorem proof_subst (closed : SubstClosed C Ax) (σ : Subst Γ Δ)
    (e : Proof C Ax t s U Q) :
    Proof C Ax (t.subst σ) (s.subst σ) (pull σ U) (pull σ Q) := by
  induction e generalizing Δ with
  | refl a => exact .refl (typing_subst σ a)
  | symm _ ih => exact .symm (ih σ)
  | trans _ _ a b => exact .trans (a σ) (b σ)
  | conseq _ h g ih => exact .conseq (ih σ) (fun i δ => h i _) (fun i δ => g i _)
  | union _ _ a b => exact .union (a σ) (b σ)
  | @existsGhost _ _ _ _ _ _ _ _ R _ ih => exact .existsGhost (Q := pull σ R) (ih σ)
  | existsData _ ih =>
    have h := ih σ.lift
    rw [LTm.wk_subst_lift, LTm.wk_subst_lift, extend_eq, pull_lift] at h
    exact .existsData h
  | frame F _ ih => exact .frame (fun i δ => F i (C.interp.subst σ δ)) (ih σ)
  | empty => exact .empty ..
  | fst _ ih => exact .fst (ih σ)
  | snd _ ih => exact .snd (ih σ)
  | pair _ _ a b => exact .pair (a σ) (b σ)
  | lam _ ih =>
    have h := ih σ.lift
    rw [extend_eq, pull_lift] at h
    exact .lam h
  | app eq _ ih =>
    have h := Proof.app (value_eq σ eq) (ih σ)
    rw [Interp.interpP_subst] at h
    exact h
  | @let_ I Γ L A W R v w r s eq _ ih =>
    have h := ih σ.lift
    rw [extend_eq, test_eq σ W v (fun x => x)] at h
    exact .let_ (value_eq σ eq) h
  | letpair eq _ ih =>
    have h := ih σ.lift.lift
    rw [extend_eq, extend_eq, pair_eq] at h
    exact .letpair (value_eq σ eq) h
  | @case I Γ L A B W R v w r r' s s' eq _ _ a b =>
    have h := a σ.lift
    have g := b σ.lift
    rw [extend_eq, test_eq σ W v Sum.inl] at h
    rw [extend_eq, test_eq σ W v Sum.inr] at g
    exact .case (value_eq σ eq) h g
  | op a eq _ ih =>
    obtain ⟨b, pre, post⟩ := witness_subst σ a
    have h := ih σ.lift
    rw [extend_eq, ← post] at h
    rw [← pre]
    exact .op b (value_eq σ eq) h
  | slet _ _ a b => exact .slet (a σ) (b σ)
  | fix _ _ a b => exact .fix (a σ) (b σ)
  | plain p a b => exact .plain (plain_subst σ p) (typing_subst σ a) (typing_subst σ b)
  | zero v a b => exact .zero (v.subst σ) (typing_subst σ a) (typing_subst σ b)
  | rewrite r v w eq a b =>
    have h := typing_subst σ a
    have g := typing_subst σ b
    simp only [LTm.subst_subst₁] at h g ⊢
    exact .rewrite _ _ _ (fun i δ z k => by rw [val, val]; exact eq i _ z k) h g
  | unif pure a b c h _ d ih =>
    have sq := ih σ
    have endpt := typing_subst σ d
    simp only [LTm.subst_ssubst, Spec.back, LTm.subst] at sq endpt ⊢
    exact .unif (pure.subst σ)
      (typing_subst σ a) (typing_subst σ b) (typing_subst σ c) (typing_subst σ h) sq endpt
  | given p a b => exact .given (closed σ _ _ _ _ p) (typing_subst σ a) (typing_subst σ b)

section FrameFree

variable {I : Type} {U : Pred C I Γ P} {Q : Pred C I Γ (.lab L)}
    {Ax : Leaves.{0} C} {effects : Bool}

theorem normal_subst (G : Ghosts C) (σ : Subst Γ Δ) (d : Normal C t U Q) :
    Normal C (t.subst σ) (pull σ U) (pull σ Q) :=
  (finite_iff_normal G).mp (typing_subst σ d.typing)

-- The frame-free grammar has a second simulation flag. Rebuild
-- its derivation in this grammar so neither flag needs to be weakened.
theorem free_subst (G : Ghosts C) (closed : SubstClosed C Ax) (σ : Subst Γ Δ)
    (e : Free C Ax effects t s U Q) :
    Free C Ax effects (t.subst σ) (s.subst σ) (pull σ U) (pull σ Q) := by
  induction e generalizing Δ with
  | refl a => exact .refl (normal_subst G σ a)
  | symm _ ih => exact .symm (ih σ)
  | trans _ _ a b => exact .trans (a σ) (b σ)
  | conseq _ h g ih => exact .conseq (ih σ) (fun i δ => h i _) (fun i δ => g i _)
  | union _ _ a b => exact .union (a σ) (b σ)
  | @existsGhost _ _ _ _ _ _ _ _ R _ ih => exact .existsGhost (Q := pull σ R) (ih σ)
  | existsData _ ih =>
    have h := ih σ.lift
    rw [LTm.wk_subst_lift, LTm.wk_subst_lift, extend_eq, pull_lift] at h
    exact .existsData h
  | empty => exact .empty ..
  | fst _ ih => exact .fst (ih σ)
  | snd _ ih => exact .snd (ih σ)
  | pair _ _ a b => exact .pair (a σ) (b σ)
  | lam _ ih =>
    have h := ih σ.lift
    rw [extend_eq, pull_lift] at h
    exact .lam h
  | app eq _ ih =>
    have h := Free.app (value_eq σ eq) (ih σ)
    rw [Interp.interpP_subst] at h
    exact h
  | @let_ I Γ L A W R v w r s eq _ ih =>
    have h := ih σ.lift
    rw [extend_eq, test_eq σ W v (fun x => x)] at h
    exact .let_ (value_eq σ eq) h
  | letpair eq _ ih =>
    have h := ih σ.lift.lift
    rw [extend_eq, extend_eq, pair_eq] at h
    exact .letpair (value_eq σ eq) h
  | @case I Γ L A B W R v w r r' s s' eq _ _ a b =>
    have h := a σ.lift
    have g := b σ.lift
    rw [extend_eq, test_eq σ W v Sum.inl] at h
    rw [extend_eq, test_eq σ W v Sum.inr] at g
    exact .case (value_eq σ eq) h g
  | op a eq _ ih =>
    obtain ⟨b, pre, post⟩ := witness_subst σ a
    have h := ih σ.lift
    rw [extend_eq, ← post] at h
    rw [← pre]
    exact .op b (value_eq σ eq) h
  | slet _ _ a b => exact .slet (a σ) (b σ)
  | fix _ _ a b => exact .fix (a σ) (b σ)
  | plain p a b => exact .plain (plain_subst σ p) (normal_subst G σ a) (normal_subst G σ b)
  | zero v a b => exact .zero (v.subst σ) (normal_subst G σ a) (normal_subst G σ b)
  | rewrite r v w eq a b =>
    have h := normal_subst G σ a
    have g := normal_subst G σ b
    simp only [LTm.subst_subst₁] at h g ⊢
    exact .rewrite _ _ _ (fun i δ z k => by rw [val, val]; exact eq i _ z k) h g
  | sim allowed a b c h _ d ih =>
    have sq := ih σ
    have endpt := normal_subst G σ d
    simp only [LTm.subst_ssubst, Spec.back, LTm.subst] at sq endpt ⊢
    exact .sim (allowed.imp_right (fun p => p.subst σ))
      (normal_subst G σ a) (normal_subst G σ b) (normal_subst G σ c) (normal_subst G σ h) sq endpt
  | given p a b => exact .given (closed σ _ _ _ _ p) (normal_subst G σ a) (normal_subst G σ b)

end FrameFree

end Silmaril.SSA.PowersetStructural.Proofs
