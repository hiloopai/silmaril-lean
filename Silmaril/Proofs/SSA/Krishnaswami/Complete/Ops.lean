module

public import Silmaril.SSA.Krishnaswami.Complete.Ops.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Complete/Ops.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

variable {S : Sig}

open Tm

namespace Eqv

variable {Δ Δ' A A' B C : S.Ty}

theorem proof_bindT_assoc (f : Tm S .imp [Δ] A) (g : Tm S .imp [.prod Δ A] B)
    (h : Tm S .imp [.prod Δ B] C) :
    Eqv (bindT (bindT f g) h)
      (bindT f (bindT g (h.inst (pair (pr₁ (pr₁ (var .z))) (pr₂ (var .z)))))) := by
  simp only [bindT, tmnorm]
  tm_beta
  have e := Eqv.let_assoc f (g.inst (.pair (.var (.s .z)) (.var .z)))
    (h.inst (.pair (.var (.s .z)) (.var .z)))
  simpa only [tmnorm] using e

theorem proof_caseT_inl (g₁ : Tm S .imp [.prod Δ A] C) (g₂ : Tm S .imp [.prod Δ B] C) :
    Eqv ((caseT g₁ g₂).inst (pair (pr₁ (var .z)) (inl (pr₂ (var .z))))) g₁ := by
  simp only [caseT, tmnorm]
  tm_beta
  have e := Eqv.case_beta_l_pure (Γ := [.prod Δ A]) (pr₂ (var .z))
    (g₁.inst (.pair (pr₁ (.var (.s .z))) (.var .z)))
    (g₂.inst (.pair (pr₁ (.var (.s .z))) (.var .z)))
  simp only [tmnorm] at e
  exact e.trans (inst_pair_eta g₁)

theorem proof_caseT_inr (g₁ : Tm S .imp [.prod Δ A] C) (g₂ : Tm S .imp [.prod Δ B] C) :
    Eqv ((caseT g₁ g₂).inst (pair (pr₁ (var .z)) (inr (pr₂ (var .z))))) g₂ := by
  simp only [caseT, tmnorm]
  tm_beta
  have e := Eqv.case_beta_r_pure (Γ := [.prod Δ B]) (pr₂ (var .z))
    (g₁.inst (.pair (pr₁ (.var (.s .z))) (.var .z)))
    (g₂.inst (.pair (pr₁ (.var (.s .z))) (.var .z)))
  simp only [tmnorm] at e
  exact e.trans (inst_pair_eta g₂)

theorem proof_caseT_eta (g : Tm S .imp [.prod Δ (.sum A B)] C) :
    Eqv (caseT (g.inst (pair (pr₁ (var .z)) (inl (pr₂ (var .z)))))
      (g.inst (pair (pr₁ (var .z)) (inr (pr₂ (var .z)))))) g := by
  simp only [caseT, tmnorm]
  tm_beta
  have e := Eqv.case_eta_pure (Γ := [.prod Δ (.sum A B)]) (pr₂ (var .z))
    (g.inst (.pair (pr₁ (.var (.s .z))) (.var .z)))
  simp only [tmnorm] at e
  exact e.trans (inst_pair_eta g)

theorem proof_abortT_eta (g : Tm S .imp [.prod Δ .zero] C) : Eqv g abortT := by
  have e := Eqv.zero_eta_pure (Γ := [.prod Δ .zero]) (pr₂ (var .z))
    (g.inst (.pair (pr₁ (.var (.s .z))) (.var .z)))
  simp only [tmnorm] at e
  exact (e.trans (inst_pair_eta g)).symm

theorem proof_iterT_fix (g : Tm S .imp [.prod Δ A] (.sum B A)) :
    Eqv (iterT g)
      (bindT g (caseT (pr₂ (var .z))
        ((iterT g).inst (pair (pr₁ (pr₁ (var .z))) (pr₂ (var .z)))))) := by
  simp only [iterT, bindT, caseT, tmnorm]
  tm_beta
  have e₁ := Eqv.iter_beta (Γ := [.prod Δ A]) (pr₂ (var .z))
    (g.inst (.pair (pr₁ (.var (.s .z))) (.var .z)))
  have e₂ := Eqv.let_beta (Γ := [.prod Δ A]) (pr₂ (var .z))
    (case (g.inst (.pair (pr₁ (.var (.s .z))) (.var .z))) (var .z)
      (iter (var .z) (g.inst (.pair (pr₁ (.var (.s .z))) (.var .z))).wk₁₂))
  have e₃ := Eqv.case_bind g (var .z : Tm S .imp [B, .prod Δ A] B)
    (iter (var .z) (g.inst (.pair (pr₁ (.var (.s (.s .z)))) (.var .z))))
  simp only [tmnorm] at e₁ e₂ e₃
  exact e₁.trans (e₂.trans ((Eqv.case_congr (inst_pair_eta g) (.refl _) (.refl _)).trans e₃))

theorem proof_iterT_bind (g : Tm S .imp [.prod Δ A] (.sum B A)) (h : Tm S .imp [.prod Δ B] C) :
    Eqv (bindT (iterT g) (h.inst (pair (pr₁ (pr₁ (var .z))) (pr₂ (var .z)))))
      (iterT (bindT g (caseT
        (bindT (h.inst (pair (pr₁ (pr₁ (var .z))) (pr₂ (var .z)))) (inl (pr₂ (var .z))))
        (inr (pr₂ (var .z)))))) := by
  simp only [iterT, bindT, caseT, tmnorm]
  tm_beta
  have e₁ := Eqv.let_iter (Γ := [.prod Δ A]) (pr₂ (var .z))
    (g.inst (.pair (pr₁ (.var (.s .z))) (.var .z)))
    (h.inst (.pair (pr₁ (.var (.s .z))) (.var .z)))
  have e₂ := Eqv.case_bind (g.inst (.pair (pr₁ (.var (.s .z))) (.var .z)))
    (inl (h.inst (.pair (pr₁ (.var (.s (.s .z)))) (.var .z))) :
      Tm S .imp [B, A, .prod Δ A] (.sum C A))
    (inr (var .z))
  have e₃ := Eqv.inl_bind (B := A)
    (h.inst (.pair (pr₁ (.var (.s (.s (.s .z))))) (.var .z)) :
      Tm S .imp [B, .sum B A, A, .prod Δ A] C)
  simp only [tmnorm] at e₁ e₂ e₃
  exact e₁.trans (.iter_congr (.refl _)
    (e₂.trans (.let_congr (.refl _) (.case_congr (.refl _) e₃ (.refl _)))))

theorem proof_iterT_codiag (g : Tm S .imp [.prod Δ A] (.sum (.sum B A) A)) :
    Eqv (iterT (iterT g))
      (iterT (bindT g (caseT (pr₂ (var .z)) (inr (pr₂ (var .z)))))) := by
  simp only [iterT, bindT, caseT, tmnorm]
  tm_beta
  have e₁ := Eqv.codiag (Γ := [.prod Δ A]) (pr₂ (var .z))
    (g.inst (.pair (pr₁ (.var (.s .z))) (.var .z)))
  have e₂ := Eqv.case_bind (g.inst (.pair (pr₁ (.var (.s .z))) (.var .z)))
    (var .z : Tm S .imp [.sum B A, A, .prod Δ A] (.sum B A)) (inr (var .z))
  simp only [tmnorm] at e₁ e₂
  exact e₁.trans (.iter_congr (.refl _) e₂)

theorem proof_iterT_unif (h : Tm S .pure [.prod Δ A] A') (g : Tm S .imp [.prod Δ A] (.sum B A))
    (g' : Tm S .imp [.prod Δ A'] (.sum B A'))
    (hyp : Eqv
      (bindT g (caseT (inl (pr₂ (var .z)))
        (inr (h.inst (pair (pr₁ (pr₁ (var .z))) (pr₂ (var .z)))).up)))
      (g'.inst (pair (pr₁ (var .z)) h))) :
    Eqv (iterT g) ((iterT g').inst (pair (pr₁ (var .z)) h)) := by
  -- the hypothesis, as an equation between the bodies of the two loops
  have hyp' : Eqv
      (case (g.inst (.pair (pr₁ (.var (.s .z))) (.var .z))) (inl (var .z))
        (inr (h.inst (.pair (pr₁ (.var (.s .z))) (.var .z))).up.wk₁) :
          Tm S .imp [A, .prod Δ A] (.sum B A'))
      ((g'.inst (.pair (pr₁ (.var (.s .z))) (.var .z))).substTop
        (h.inst (.pair (pr₁ (.var (.s .z))) (.var .z)))) := by
    have e₀ := hyp.subst (Subst.one (.pair (pr₁ (.var (.s .z))) (.var .z)) :
      Subst [.prod Δ A] [A, .prod Δ A])
    have e₁ := Eqv.case_bind (g.inst (.pair (pr₁ (.var (.s .z))) (.var .z)))
      (inl (var .z) : Tm S .imp [B, A, .prod Δ A] (.sum B A'))
      (inr (h.inst (.pair (pr₁ (.var (.s (.s .z)))) (.var .z))).up)
    simp only [bindT, caseT, tmnorm] at e₀ e₁ ⊢
    refine e₁.trans (Eqv.trans ?_ (e₀.trans ?_))
    · tm_beta
      exact .refl _
    · tm_beta
      exact .refl _
  have e₂ := Eqv.unif (Γ := [.prod Δ A]) (pr₂ (var .z))
    (h.inst (.pair (pr₁ (.var (.s .z))) (.var .z)))
    (g.inst (.pair (pr₁ (.var (.s .z))) (.var .z)))
    (g'.inst (.pair (pr₁ (.var (.s .z))) (.var .z))) hyp'
  have e₃ := Eqv.let_beta (Γ := [.prod Δ A]) (pr₂ (var .z))
    (h.inst (.pair (pr₁ (.var (.s .z))) (.var .z))).up
  have e₄ : Eqv (h.inst (.pair (pr₁ (.var .z)) (pr₂ (.var .z)))).up h.up :=
    PEqv.of_eq (inst_var h) |> (PEqv.inst_congr_right h (PEqv.pair_eta (var .z))).trans
  simp only [iterT, tmnorm] at e₂ e₃ ⊢
  refine (e₂.trans (.iter_congr (e₃.trans e₄) (.refl _))).trans ?_
  tm_beta
  exact .refl _

end Eqv

end SSA
