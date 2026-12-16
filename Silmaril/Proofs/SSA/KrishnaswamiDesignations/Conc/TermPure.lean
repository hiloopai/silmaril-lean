module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.TermPure.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/TermPure.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩}

theorem CTm.proof_choice_subst {Γ Δ : Ctx S} {ξ : Comp Γ} {l : S.LTy} (r r' : CTm T Γ ξ l .reg)
    {ζ : Comp Δ} (σ : MSubst ξ ζ) :
    (CTm.choice r r').subst σ = CTm.choice (r.subst σ) (r'.subst σ) := by
  show CTm.op _ (I.flip.unit.subst σ.val) (.case (I.flip.scrut.subst σ.liftC.val)
    (r.wk.wk.subst σ.liftC.liftC) (r'.wk.wk.subst σ.liftC.liftC)) = _
  erw [CTm.subst_wk, CTm.subst_wk, CTm.subst_wk, CTm.subst_wk, Sig.Flip.unit_subst,
    Sig.Flip.scrut_subst]
  rfl

namespace CTm.Pure

theorem proof_subst {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {P : S.CTy} {t : CTm T Γ ξ l P} (h : t.Pure) :
    ∀ {Δ : Ctx S} {ζ : Comp Δ} (σ : MSubst ξ ζ), (t.subst σ).Pure := by
  induction h with
  | stoup => intro Δ ζ σ; exact .stoup
  | fst _ ih => intro Δ ζ σ; exact .fst (ih σ)
  | snd _ ih => intro Δ ζ σ; exact .snd (ih σ)
  | pair _ _ ih ih' => intro Δ ζ σ; exact .pair (ih σ) (ih' σ)
  | top => intro Δ ζ σ; exact .top
  | lam _ ih => intro Δ ζ σ; exact .lam (ih σ.liftC)
  | app v _ ih => intro Δ ζ σ; exact .app _ (ih σ)
  | let_ v _ ih => intro Δ ζ σ; exact .let_ _ (ih σ.liftC)
  | letpair v _ ih => intro Δ ζ σ; exact .letpair _ (ih σ.liftC.liftC)
  | case v _ _ ih ih' => intro Δ ζ σ; exact .case _ (ih σ.liftC) (ih' σ.liftC)
  | abort v => intro Δ ζ σ; exact .abort _
  | slet _ _ ih ih' => intro Δ ζ σ; exact .slet (ih σ) (ih' σ)

theorem proof_ren {Γ Δ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {P : S.CTy} {t : CTm T Γ ξ l P} (h : t.Pure)
    {ζ : Comp Δ} (ρ : MRen ξ ζ) :
    (t.ren ρ).Pure := by
  rw [← CTm.subst_ofRen]
  exact h.proof_subst _

theorem proof_wk {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {P : S.CTy} {A : S.Ty} {t : CTm T Γ ξ l P}
    (h : t.Pure) :
    (t.wk (A := A)).Pure :=
  h.proof_ren _

theorem proof_ssubst {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {P : S.CTy} {u : CTm T Γ ξ l P} (h : u.Pure) :
    ∀ {l₀ : S.LTy} {θ : CTm T Γ ξ l₀ (.lab l)}, θ.Pure → (u.ssubst θ).Pure := by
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

end CTm.Pure

theorem CTm.Pure.proof_isRet {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {P : S.CTy} {t : CTm T Γ ξ l P}
    (h : t.Pure) :
    ∀ γ : I.env Γ, CSem.IsRet (t.den γ) := by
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
  | app v _ ih => intro γ; exact ih γ (I.val v.lg γ)
  | let_ v _ ih => intro γ; exact ih (γ, I.val v.lg γ)
  | letpair v _ ih => intro γ; exact ih ((γ, (I.val v.lg γ).1), (I.val v.lg γ).2)
  | @case Γ ξ l A B v r₁ r₂ _ _ ih ih' =>
    intro γ
    show ∃ z, (match I.val v.lg γ with
      | .inl a => r₁.den (γ, a)
      | .inr b => r₂.den (γ, b)) = Tree.ret z
    cases I.val v.lg γ with
    | inl a => exact ih (γ, a)
    | inr b => exact ih' (γ, b)
  | abort v => intro γ; exact (I.val v.lg γ).elim
  | @slet Γ ξ l k P t u _ _ ih ih' =>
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

theorem CTm.Pure.proof_exists_map {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {h : CTm T Γ ξ l (.lab k)}
    (hp : h.Pure)
    (γ : I.env Γ) : ∃ τ : I.lab k → I.lab l, (∀ e, h.den γ e = Tree.ret (τ e)) ∧
      FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) τ := by
  choose τ hτ using hp.proof_isRet γ
  refine ⟨τ, hτ, fun π hπ e => ?_⟩
  have h1 := h.funSupports_den γ π hπ e
  rw [hτ, hτ, Tree.smul_ret] at h1
  exact Tree.ret_inj h1

end Ref

end SSA.Designated
