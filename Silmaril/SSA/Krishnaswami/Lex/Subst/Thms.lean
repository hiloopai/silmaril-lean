module

public import Silmaril.SSA.Krishnaswami.Lex.Subst.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Lex.Subst

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Lex/Subst.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

variable {S : Sig}

open LTm Tm

namespace Rgn

variable {Γ Δ : Ctx S} {K K' L N : Ctx S}

/-- (E2)(a), ssa.md §2.3: `⟦[σ]r⟧ = ⟦r⟧[σ]`. -/
theorem tr_subst (r : Rgn S Γ L) (σ : Subst Γ Δ) : LEqv (r.subst σ).tr (r.tr.subst σ) :=
  proof_tr_subst r σ

theorem tr_subst₁ {A : S.Ty} (r : Rgn S (A :: Γ) L) (a : Tm S .pure Γ A) :
    LEqv (r.subst₁ a).tr (r.tr.subst₁ a) :=
  proof_tr_subst₁ r a

namespace LSubst

theorem tr_wk {B : S.Ty} (σ : LSubst S Γ K K') : (σ.wk (B := B)).tr = σ.tr.wk :=
  proof_tr_wk σ

end LSubst

/-- (∗) of ssa.md §2.3: `⟦σ'⟧ = ⟦σ⟧ ⋆ id`. -/
theorem LSubst.tr_up (N : Ctx S) (σ : LSubst S Γ K K') :
    LEqv (σ.up N).tr (liftRcd N σ.tr) :=
  LSubst.proof_tr_up N σ

/-- (E2)(b), ssa.md §2.3: `⟦[σ]r⟧_K' = ⟦r⟧_K[⟦σ⟧/k]`. -/
theorem tr_lsubst (r : Rgn S Γ K) (σ : LSubst S Γ K K') :
    LEqv (r.lsubst σ).tr (r.tr.ssubst σ.tr) :=
  proof_tr_lsubst r σ

/-! ## `≈` is closed under substitution and weakening (ssa.md §2.4) -/

namespace Eqv

theorem ren {r r' : Rgn S Γ L} (h : Eqv r r') (ρ : Ren Γ Δ) : Eqv (r.ren ρ) (r'.ren ρ) := by
  unfold Eqv; rw [tr_ren, tr_ren]; exact LEqv.ren h ρ

theorem subst {r r' : Rgn S Γ L} (h : Eqv r r') (σ : Subst Γ Δ) :
    Eqv (r.subst σ) (r'.subst σ) :=
  (tr_subst r σ).trans ((LEqv.subst h σ).trans (tr_subst r' σ).symm)

theorem lren {r r' : Rgn S Γ K} (h : Eqv r r') (ρ : Ren K K') : Eqv (r.lren ρ) (r'.lren ρ) :=
  (tr_lren r ρ).trans ((LEqv.ssubst_left h _).trans (tr_lren r' ρ).symm)

/-- `[σ]r ≈ [σ']r'` when `r ≈ r'` and `σ(ℓ) ≈ σ'(ℓ)` for every `ℓ`. -/
theorem lsubst {r r' : Rgn S Γ K} (h : Eqv r r') {σ σ' : LSubst S Γ K K'}
    (hσ : ∀ ⦃A : S.Ty⦄ (x : Var K A), Eqv (σ x) (σ' x)) : Eqv (r.lsubst σ) (r'.lsubst σ') :=
  (tr_lsubst r σ).trans ((LEqv.ssubst h
    (LEqv.rcd_congr K fun _ x => .lam_congr (hσ x))).trans (tr_lsubst r' σ').symm)

end Eqv

end Rgn

end SSA
