module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.TermPure.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/TermPure.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I}

theorem CTmD16.proof_choice_subst {Γ Δ : Ctx S} {l : S.LTy} (r r' : CTmD16 T Γ l .reg) (σ : Subst Γ Δ) :
    (CTmD16.choice r r').subst σ = CTmD16.choice (r.subst σ) (r'.subst σ) := by
  show CTmD16.op _ (I.flip.unit.subst σ) (.case (I.flip.scrut.subst σ.lift)
    (r.wk.wk.subst σ.lift.lift) (r'.wk.wk.subst σ.lift.lift)) = _
  rw [CTmD16.subst_wk, CTmD16.subst_wk, CTmD16.subst_wk, CTmD16.subst_wk, Sig.Flip.unit_subst,
    Sig.Flip.scrut_subst]
  rfl

namespace CTmD16.Pure

theorem proof_subst {Γ : Ctx S} {l : S.LTy} {P : S.CTy} {t : CTmD16 T Γ l P} (h : t.Pure) :
    ∀ {Δ : Ctx S} (σ : Subst Γ Δ), (t.subst σ).Pure := by
  induction h with
  | stoup => intro Δ σ; exact .stoup
  | fst _ ih => intro Δ σ; exact .fst (ih σ)
  | snd _ ih => intro Δ σ; exact .snd (ih σ)
  | pair _ _ ih ih' => intro Δ σ; exact .pair (ih σ) (ih' σ)
  | top => intro Δ σ; exact .top
  | lam _ ih => intro Δ σ; exact .lam (ih σ.lift)
  | app v _ ih => intro Δ σ; exact .app _ (ih σ)
  | let_ v _ ih => intro Δ σ; exact .let_ _ (ih σ.lift)
  | letpair v _ ih => intro Δ σ; exact .letpair _ (ih σ.lift.lift)
  | case v _ _ ih ih' => intro Δ σ; exact .case _ (ih σ.lift) (ih' σ.lift)
  | abort v => intro Δ σ; exact .abort _
  | slet _ _ ih ih' => intro Δ σ; exact .slet (ih σ) (ih' σ)

theorem proof_ren {Γ Δ : Ctx S} {l : S.LTy} {P : S.CTy} {t : CTmD16 T Γ l P} (h : t.Pure) (ρ : Ren Γ Δ) :
    (t.ren ρ).Pure := by
  rw [← CTmD16.subst_ofRen]
  exact h.proof_subst _

theorem proof_wk {Γ : Ctx S} {l : S.LTy} {P : S.CTy} {A : S.Ty} {t : CTmD16 T Γ l P} (h : t.Pure) :
    (t.wk (A := A)).Pure :=
  h.proof_ren _

theorem proof_ssubst {Γ : Ctx S} {l : S.LTy} {P : S.CTy} {u : CTmD16 T Γ l P} (h : u.Pure) :
    ∀ {l₀ : S.LTy} {θ : CTmD16 T Γ l₀ (.lab l)}, θ.Pure → (u.ssubst θ).Pure := by
  induction h with
  | stoup => intro l₀ θ hθ; exact hθ
  | fst _ ih => intro l₀ θ hθ; exact .fst (ih hθ)
  | snd _ ih => intro l₀ θ hθ; exact .snd (ih hθ)
  | pair _ _ ih ih' => intro l₀ θ hθ; exact .pair (ih hθ) (ih' hθ)
  | top => intro l₀ θ hθ; exact .top
  | lam _ ih => intro l₀ θ hθ; exact .lam (ih hθ.proof_wk)
  | app v _ ih => intro l₀ θ hθ; exact .app _ (ih hθ)
  | let_ v _ ih => intro l₀ θ hθ; exact .let_ _ (ih hθ.proof_wk)
  | letpair v _ ih => intro l₀ θ hθ; exact .letpair _ (ih hθ.proof_wk.proof_wk)
  | case v _ _ ih ih' => intro l₀ θ hθ; exact .case _ (ih hθ.proof_wk) (ih' hθ.proof_wk)
  | abort v => intro l₀ θ hθ; exact .abort _
  | slet hu _ ih _ => intro l₀ θ hθ; exact .slet (ih hθ) ‹_›

end CTmD16.Pure

theorem CTmD16.Pure.proof_isRet {Γ : Ctx S} {l : S.LTy} {P : S.CTy} {t : CTmD16 T Γ l P} (h : t.Pure) :
    ∀ γ : I.env Γ, CSemD16.IsRet (t.den γ) := by
  induction h with
  | stoup => intro γ e; exact ⟨e, rfl⟩
  | fst _ ih => intro γ e; exact ih γ (.inl e)
  | snd _ ih => intro γ e; exact ih γ (.inr e)
  | pair _ _ ih ih' =>
    intro γ e
    cases e with
    | inl e => exact ih γ e
    | inr e => exact ih' γ e
  | top => intro γ e; exact e.elim
  | lam _ ih => intro γ a; exact ih (γ, a)
  | app v _ ih => intro γ; exact ih γ (I.val v γ)
  | let_ v _ ih => intro γ; exact ih (γ, I.val v γ)
  | letpair v _ ih => intro γ; exact ih ((γ, (I.val v γ).1), (I.val v γ).2)
  | @case Γ l A B v r₁ r₂ _ _ ih ih' =>
    intro γ
    show ∃ z, (match I.val v γ with
      | .inl a => r₁.den (γ, a)
      | .inr b => r₂.den (γ, b)) = Tree.ret z
    cases I.val v γ with
    | inl a => exact ih (γ, a)
    | inr b => exact ih' (γ, b)
  | abort v => intro γ; exact (I.val v γ).elim
  | @slet Γ l k P t u _ _ ih ih' =>
    intro γ
    cases P with
    | lab m =>
      intro e
      obtain ⟨z, hz⟩ := ih' γ e
      obtain ⟨z', hz'⟩ := ih γ z
      exact ⟨z', by show Tree.bind (u.den γ e) (t.den γ) = _; rw [hz, Tree.ret_bind, hz']⟩
    | reg =>
      obtain ⟨z, hz⟩ := ih' γ
      obtain ⟨z', hz'⟩ := ih γ z
      exact ⟨z', by show Tree.bind (u.den γ) (t.den γ) = _; rw [hz, Tree.ret_bind, hz']⟩

theorem CTmD16.Pure.proof_exists_map {Γ : Ctx S} {l k : S.LTy} {h : CTmD16 T Γ l (.lab k)} (hp : h.Pure)
    (γ : I.env Γ) : ∃ τ : I.lab k → I.lab l, (∀ e, h.den γ e = Tree.ret (τ e)) ∧
      FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) τ := by
  choose τ hτ using hp.proof_isRet γ
  refine ⟨τ, hτ, fun π hπ e => ?_⟩
  have h1 := h.funSupports_den γ π hπ e
  rw [hτ, hτ, Tree.smul_ret] at h1
  exact Tree.ret_inj h1

end Ref

end SSA
