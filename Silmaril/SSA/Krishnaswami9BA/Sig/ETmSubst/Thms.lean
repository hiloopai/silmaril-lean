module

public import Silmaril.SSA.Krishnaswami9BA.Sig.ETmSubst.Defs
import Silmaril.Proofs.SSA.Krishnaswami9BA.Sig.ETmSubst

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Sig/ETmSubst.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

variable {S : Sig}

namespace ETm

variable {tid lck : S.Base} {Γ Δ Θ : Ctx S} {L L₀ L₁ M : S.LTy} {P : S.CTy} {A B A' : S.Ty}

variable {Γ Δ Θ : Ctx S} {L L₀ L₁ M : S.LTy} {P : S.CTy} {A B A' : S.Ty}

/-- `e[(x, y)/w][v/x, w'/y] ≡ e[(v, w')/w]`. -/
theorem subst_pair_subst₂ (e : ETm S tid lck (.prod A B :: Γ) L P) (v : Tm S .pure Γ A)
    (w : Tm S .pure Γ B) : (e.subst Subst.pair).subst₂ v w = e.subst₁ (.pair v w) :=
  proof_subst_pair_subst₂ e v w

/-! ## Stoup substitution -/

/-- `k[θ/k] ≡ θ`. -/
@[simp]
theorem stoup_ssubst (θ : ETm S tid lck Γ L₀ (.lab L)) : (stoup : ETm S tid lck Γ L (.lab L)).ssubst θ = θ :=
  proof_stoup_ssubst θ

/-- `u[k/k] ≡ u`. -/
@[simp]
theorem ssubst_stoup (u : ETm S tid lck Γ L P) : u.ssubst stoup = u :=
  proof_ssubst_stoup u

/-- Renaming commutes with stoup substitution. -/
theorem ren_ssubst (u : ETm S tid lck Γ L P) (θ : ETm S tid lck Γ L₀ (.lab L)) (ρ : Ren Γ Δ) :
    (u.ssubst θ).ren ρ = (u.ren ρ).ssubst (θ.ren ρ) := by
  induction u generalizing Δ L₀ <;> simp_all [ssubst, ETm.ren, wk_ren_lift]

/-- Substitution of values commutes with stoup substitution. -/
theorem subst_ssubst (u : ETm S tid lck Γ L P) (θ : ETm S tid lck Γ L₀ (.lab L)) (σ : Subst Γ Δ) :
    (u.ssubst θ).subst σ = (u.subst σ).ssubst (θ.subst σ) := by
  induction u generalizing Δ L₀ <;> simp_all [ssubst, ETm.subst, wk_subst_lift]

/-- Weakening commutes with stoup substitution. -/
theorem wk_ssubst (u : ETm S tid lck Γ L P) (θ : ETm S tid lck Γ L₀ (.lab L)) :
    (u.ssubst θ).wk (B := A) = u.wk.ssubst θ.wk :=
  ren_ssubst u θ Ren.wk

/-- Stoup substitution is associative: `u[t/k][θ/k₀] ≡ u[t[θ/k₀]/k]`. -/
theorem ssubst_ssubst (u : ETm S tid lck Γ L P) (t : ETm S tid lck Γ L₁ (.lab L)) (θ : ETm S tid lck Γ L₀ (.lab L₁)) :
    (u.ssubst t).ssubst θ = u.ssubst (t.ssubst θ) := by
  induction u generalizing L₀ L₁ <;> simp_all [ssubst, wk_ssubst]

/-- A single value substitution commutes with stoup substitution, when the value variable is
not free in the label term: `u[θ/k][v/x] ≡ u[v/x][θ/k]`. -/
theorem ssubst_wk_subst₁ (u : ETm S tid lck (A :: Γ) L P) (θ : ETm S tid lck Γ L₀ (.lab L)) (v : Tm S .pure Γ A) :
    (u.ssubst θ.wk).subst₁ v = (u.subst₁ v).ssubst θ := by
  rw [subst₁, subst_ssubst]; exact congrArg _ (subst₁_wk θ v)

/-- The same for a double substitution. -/
theorem ssubst_wk_subst₂ (u : ETm S tid lck (B :: A :: Γ) L P) (θ : ETm S tid lck Γ L₀ (.lab L)) (v : Tm S .pure Γ A)
    (w : Tm S .pure Γ B) : (u.ssubst θ.wk.wk).subst₂ v w = (u.subst₂ v w).ssubst θ := by
  rw [subst₂, subst_ssubst]; exact congrArg _ (subst₂_wk_wk θ v w)

/-- The same for `[(x, y)/w]`. -/
theorem ssubst_wk_subst_pair (u : ETm S tid lck (.prod A B :: Γ) L P) (θ : ETm S tid lck Γ L₀ (.lab L)) :
    (u.ssubst θ.wk).subst Subst.pair = (u.subst Subst.pair).ssubst θ.wk.wk := by
  rw [subst_ssubst, subst_pair_wk]

/-- The same for `substTop`. -/
theorem ssubst_wk_substTop (u : ETm S tid lck (A' :: Γ) L P) (θ : ETm S tid lck Γ L₀ (.lab L))
    (h : Tm S .pure (A :: Γ) A') :
    (u.ssubst θ.wk).substTop h = (u.substTop h).ssubst θ.wk := by
  rw [substTop, subst_ssubst]; exact congrArg _ (substTop_wk θ h)

/-- Weakening under a binder commutes with stoup substitution by a weakened label term. -/
theorem ssubst_wk_wk₁ (u : ETm S tid lck (A :: Γ) L P) (θ : ETm S tid lck Γ L₀ (.lab L)) :
    (u.ssubst θ.wk).wk₁ (C := B) = u.wk₁.ssubst θ.wk.wk := by
  rw [wk₁, ren_ssubst, wk_ren_lift]

/-- A renaming under a binder commutes with stoup substitution by a weakened label term. -/
theorem ssubst_wk_ren_lift (u : ETm S tid lck (A :: Γ) L P) (θ : ETm S tid lck Γ L₀ (.lab L)) (ρ : Ren Γ Δ) :
    (u.ssubst θ.wk).ren ρ.lift = (u.ren ρ.lift).ssubst (θ.ren ρ).wk := by
  rw [ren_ssubst, wk_ren_lift]

/-- A substitution under a binder commutes with stoup substitution by a weakened label term. -/
theorem ssubst_wk_subst_lift (u : ETm S tid lck (A :: Γ) L P) (θ : ETm S tid lck Γ L₀ (.lab L)) (σ : Subst Γ Δ) :
    (u.ssubst θ.wk).subst σ.lift = (u.subst σ.lift).ssubst (θ.subst σ).wk := by
  rw [subst_ssubst, wk_subst_lift]

/-- Renaming preserves purity. -/
theorem Pure.ren {u : ETm S tid lck Γ L P} (h : u.Pure) (ρ : Ren Γ Δ) : (u.ren ρ).Pure :=
  Pure.proof_ren h ρ

/-- Substitution of values preserves purity. -/
theorem Pure.subst {u : ETm S tid lck Γ L P} (h : u.Pure) (σ : Subst Γ Δ) : (u.subst σ).Pure :=
  Pure.proof_subst h σ

/-- Stoup substitution of a pure label term into a pure term is pure. -/
theorem Pure.ssubst {u : ETm S tid lck Γ L P} (h : u.Pure) {θ : ETm S tid lck Γ L₀ (.lab L)} (hθ : θ.Pure) :
    (u.ssubst θ).Pure :=
  Pure.proof_ssubst h hθ

end ETm

/-! ## A term of λ_lab, as an erased term -/

namespace LTm

variable {tid lck : S.Base} {Γ Δ : Ctx S} {L L₀ : S.LTy} {P : S.CTy} {A B A' : S.Ty}

theorem toE_ren (u : LTm S Γ L P) (ρ : Ren Γ Δ) :
    (u.ren ρ).toE tid lck = (u.toE tid lck).ren ρ := by
  induction u generalizing Δ <;> simp_all [LTm.toE, LTm.ren, ETm.ren]

theorem toE_subst (u : LTm S Γ L P) (σ : Subst Γ Δ) :
    (u.subst σ).toE tid lck = (u.toE tid lck).subst σ := by
  induction u generalizing Δ <;> simp_all [LTm.toE, LTm.subst, ETm.subst]

theorem toE_ssubst (u : LTm S Γ L P) (θ : Lbl S Γ L₀ L) :
    (u.ssubst θ).toE tid lck = (u.toE tid lck).ssubst (θ.toE tid lck) := by
  induction u generalizing L₀ <;> simp_all [LTm.toE, LTm.ssubst, ETm.ssubst, toE_ren]

/-- A pure term of λ_lab is a pure erased term. -/
theorem Pure.toE {u : LTm S Γ L P} (h : u.Pure) : (u.toE tid lck).Pure :=
  Pure.proof_toE h

end LTm

end SSA
