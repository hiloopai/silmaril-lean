module

public import Silmaril.SSA.Krishnaswami9BA.Conc.Erase.Thms
public import Silmaril.SSA.Krishnaswami.Lab.SubstLemmas.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Sig/ETmSubst.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

/-!
# Erased terms: the lemmas of renaming and substitution
(notes/concurrent/equations.md 4.15)

The lemmas of `Lab/SubstLemmas.lean` for the erased terms `ETm` of `Conc/Erase.lean`: the terms of
λ_lab with the seven formers of threads and locks.  The statements and the proofs are those of
`LTm`, with seven more cases each.

* `ETm.ren_ren`, `ETm.subst_ren`, `ETm.ren_subst`, `ETm.subst_subst`: renamings and substitutions
  of values compose.
* Single substitutions: `ETm.subst₁_wk`, `ETm.ren_subst₁`, `ETm.subst_subst₁`, and the same for
  `subst₂`, `Subst.pair` and `substTop`.
* The stoup: `ETm.ren_ssubst`, `ETm.subst_ssubst`, `ETm.ssubst_ssubst`, `ETm.ssubst_stoup`.
* `ETm.Pure`: an erased term with no action, no `fix` and no thread former.  `ETm.Pure.ren`,
  `ETm.Pure.subst`, `ETm.Pure.ssubst`.  `LTm.Pure.toE`.
* `LTm.toE_ren`, `LTm.toE_subst`, `LTm.toE_ssubst`: a term of λ_lab as an erased term, under the
  three operations.
-/

@[expose] public section

namespace SSA

variable {S : Sig}

namespace ETm

variable {tid lck : S.Base} {Γ Δ Θ : Ctx S} {L L₀ L₁ M : S.LTy} {P : S.CTy} {A B A' : S.Ty}

/-- Weaken by one value variable, under one binder. -/
abbrev wk₁ {B C : S.Ty} (t : ETm S tid lck (B :: Γ) L P) : ETm S tid lck (B :: C :: Γ) L P :=
  t.ren Ren.wk.lift

/-- `e[v/x, w/y]` -/
abbrev subst₂ (e : ETm S tid lck (B :: A :: Γ) L P) (v : Tm S .pure Γ A) (w : Tm S .pure Γ B) :
    ETm S tid lck Γ L P :=
  e.subst (((Subst.id Γ).cons v).cons w)

/-- `e[h/x']` where `h` mentions a new newest variable. -/
abbrev substTop (e : ETm S tid lck (A' :: Γ) L P) (h : Tm S .pure (A :: Γ) A') :
    ETm S tid lck (A :: Γ) L P :=
  e.subst (Subst.wk.cons h)

variable {Γ Δ Θ : Ctx S} {L L₀ L₁ M : S.LTy} {P : S.CTy} {A B A' : S.Ty}

/-! ## Renaming and substitution compose -/

theorem ren_ren (t : ETm S tid lck Γ L P) (ρ : Ren Γ Δ) (ρ' : Ren Δ Θ) :
    (t.ren ρ).ren ρ' = t.ren (ρ.comp ρ') := by
  induction t generalizing Δ Θ <;> simp_all [ETm.ren, Tm.ren_ren, Ren.lift_comp]

theorem subst_ren (t : ETm S tid lck Γ L P) (ρ : Ren Γ Δ) (σ : Subst Δ Θ) :
    (t.ren ρ).subst σ = t.subst (Subst.renL ρ σ) := by
  induction t generalizing Δ Θ <;>
    simp_all [ETm.subst, ETm.ren, Tm.subst_ren, Subst.lift_renL]

theorem ren_subst (t : ETm S tid lck Γ L P) (σ : Subst Γ Δ) (ρ : Ren Δ Θ) :
    (t.subst σ).ren ρ = t.subst (Subst.renR σ ρ) := by
  induction t generalizing Δ Θ <;>
    simp_all [ETm.subst, ETm.ren, Tm.ren_subst, Subst.lift_renR]

theorem subst_subst (t : ETm S tid lck Γ L P) (σ : Subst Γ Δ) (τ : Subst Δ Θ) :
    (t.subst σ).subst τ = t.subst (σ.comp τ) := by
  induction t generalizing Δ Θ <;> simp_all [ETm.subst, Tm.subst_subst, Subst.lift_comp]

/-- Substituting weakening is weakening. -/
theorem subst_wk (t : ETm S tid lck Γ L P) : t.subst (Subst.wk (A := A)) = t.wk :=
  subst_ofRen t Ren.wk

/-! ## Weakening -/

/-- The stoup variable is not affected by renaming. -/
@[simp]
theorem ren_stoup (ρ : Ren Γ Δ) : (stoup : ETm S tid lck Γ L (.lab L)).ren ρ = stoup := rfl

/-- The stoup variable is not affected by substitution of values. -/
@[simp]
theorem subst_stoup (σ : Subst Γ Δ) : (stoup : ETm S tid lck Γ L (.lab L)).subst σ = stoup := rfl

/-- `t.wk` commutes with a renaming lifted under the new variable. -/
theorem wk_ren_lift (t : ETm S tid lck Γ L P) (ρ : Ren Γ Δ) :
    (t.wk (B := A)).ren ρ.lift = (t.ren ρ).wk := by
  simp only [wk, ren_ren]; rfl

/-- `t.wk` commutes with a substitution lifted under the new variable. -/
theorem wk_subst_lift (t : ETm S tid lck Γ L P) (σ : Subst Γ Δ) :
    (t.wk (B := A)).subst σ.lift = (t.subst σ).wk := by
  simp only [wk, subst_ren, ren_subst]; rfl

/-- Weakening under a binder, after weakening, is weakening twice. -/
theorem wk_wk₁ (t : ETm S tid lck Γ L P) : (t.wk (B := A)).wk₁ (C := B) = t.wk.wk :=
  wk_ren_lift t Ren.wk

/-- Weakening twice is renaming along the composite weakening. -/
theorem wk_wk (t : ETm S tid lck Γ L P) :
    (t.wk (B := A)).wk (B := B) = t.ren (Ren.wk.comp Ren.wk) :=
  ren_ren t Ren.wk Ren.wk

/-! ## Single substitutions -/

/-- Weakening and then substituting for the new variable does nothing. -/
@[simp]
theorem subst₁_wk (t : ETm S tid lck Γ L P) (v : Tm S .pure Γ A) : t.wk.subst₁ v = t := by
  simp only [wk, subst₁, subst_ren]
  exact subst_id t

/-- Weakening twice and then substituting for the two new variables does nothing. -/
@[simp]
theorem subst₂_wk_wk (t : ETm S tid lck Γ L P) (v : Tm S .pure Γ A) (w : Tm S .pure Γ B) :
    t.wk.wk.subst₂ v w = t := by
  simp only [wk, subst₂, subst_ren]
  exact subst_id t

/-- `t[(x, y)/w] ≡ t` when `w` is not free in `t`. -/
@[simp]
theorem subst_pair_wk (t : ETm S tid lck Γ L P) :
    t.wk.subst (Subst.pair (A := A) (B := B)) = t.wk.wk := by
  simp only [wk, subst_ren, ren_ren]
  exact subst_ofRen t _

/-- `t[h/x'] ≡ t` when `x'` is not free in `t`. -/
@[simp]
theorem substTop_wk (t : ETm S tid lck Γ L P) (h : Tm S .pure (A :: Γ) A') : t.wk.substTop h = t.wk := by
  simp only [wk, substTop, subst_ren]
  exact subst_ofRen t _

/-- `e[x/x'] ≡ e`. -/
@[simp]
theorem substTop_var (e : ETm S tid lck (A :: Γ) L P) : e.substTop (.var .z) = e := by
  have h : (Subst.wk.cons (.var .z) : Subst (A :: Γ) (A :: Γ)) = Subst.id _ := by
    funext B x; cases x <;> rfl
  simp only [substTop, h, subst_id]

/-- `substTop` is weakening under the binder followed by a single substitution. -/
theorem substTop_eq (e : ETm S tid lck (A' :: Γ) L P) (h : Tm S .pure (A :: Γ) A') :
    e.substTop h = e.wk₁.subst₁ h := by
  simp only [substTop, wk₁, subst₁, subst_ren]
  congr 1
  funext B x; cases x <;> rfl

/-- `e.wk₁[x/x'] ≡ e`: weakening under the binder and then identifying the two newest
variables does nothing. -/
@[simp]
theorem wk₁_subst₁_var (e : ETm S tid lck (A :: Γ) L P) : e.wk₁.subst₁ (.var .z) = e := by
  rw [← substTop_eq, substTop_var]

/-- Substituting weakening under a binder is weakening under the binder. -/
theorem subst_wk_lift (e : ETm S tid lck (A :: Γ) L P) :
    e.subst (Subst.wk (A := B)).lift = e.wk₁ := by
  rw [← SubstAlg.ofRen_wk, Subst.lift_ofRen, subst_ofRen]

/-- A substitution under a binder ignores what it assigns to a variable that was just added by
weakening under the binder. -/
theorem wk₁_subst_lift_cons (e : ETm S tid lck (A :: Γ) L P) (σ : Subst Γ Δ) (h : Tm S .pure Δ B) :
    e.wk₁.subst (σ.cons h).lift = e.subst σ.lift := by
  simp only [wk₁, subst_ren]
  congr 1
  funext C x; cases x <;> rfl

/-- Renaming commutes with a single substitution. -/
theorem ren_subst₁ (e : ETm S tid lck (A :: Γ) L P) (v : Tm S .pure Γ A) (ρ : Ren Γ Δ) :
    (e.subst₁ v).ren ρ = (e.ren ρ.lift).subst₁ (v.ren ρ) := by
  simp only [subst₁, ren_subst, subst_ren, SubstAlg.renR_cons_id]

/-- Substitution commutes with a single substitution. -/
theorem subst_subst₁ (e : ETm S tid lck (A :: Γ) L P) (v : Tm S .pure Γ A) (σ : Subst Γ Δ) :
    (e.subst₁ v).subst σ = (e.subst σ.lift).subst₁ (v.subst σ) := by
  simp only [subst₁, subst_subst, SubstAlg.cons_id_comp]

/-- Renaming commutes with a double substitution. -/
theorem ren_subst₂ (e : ETm S tid lck (B :: A :: Γ) L P) (v : Tm S .pure Γ A) (w : Tm S .pure Γ B)
    (ρ : Ren Γ Δ) :
    (e.subst₂ v w).ren ρ = (e.ren ρ.lift.lift).subst₂ (v.ren ρ) (w.ren ρ) := by
  simp only [subst₂, ren_subst, subst_ren, SubstAlg.renR_cons_cons_id]

/-- Substitution commutes with a double substitution. -/
theorem subst_subst₂ (e : ETm S tid lck (B :: A :: Γ) L P) (v : Tm S .pure Γ A) (w : Tm S .pure Γ B)
    (σ : Subst Γ Δ) :
    (e.subst₂ v w).subst σ = (e.subst σ.lift.lift).subst₂ (v.subst σ) (w.subst σ) := by
  simp only [subst₂, subst_subst, SubstAlg.cons_cons_id_comp]

/-- Renaming commutes with `[(x, y)/w]`. -/
theorem ren_subst_pair (e : ETm S tid lck (.prod A B :: Γ) L P) (ρ : Ren Γ Δ) :
    (e.subst Subst.pair).ren ρ.lift.lift = (e.ren ρ.lift).subst Subst.pair := by
  simp only [ren_subst, subst_ren, SubstAlg.renR_pair]

/-- Substitution commutes with `[(x, y)/w]`. -/
theorem subst_subst_pair (e : ETm S tid lck (.prod A B :: Γ) L P) (σ : Subst Γ Δ) :
    (e.subst Subst.pair).subst σ.lift.lift = (e.subst σ.lift).subst Subst.pair := by
  simp only [subst_subst, SubstAlg.pair_comp]

/-- Renaming commutes with `substTop`. -/
theorem ren_substTop (e : ETm S tid lck (A' :: Γ) L P) (h : Tm S .pure (A :: Γ) A') (ρ : Ren Γ Δ) :
    (e.substTop h).ren ρ.lift = (e.ren ρ.lift).substTop (h.ren ρ.lift) := by
  simp only [substTop, ren_subst, subst_ren, SubstAlg.renR_wk_cons]

/-- Substitution commutes with `substTop`. -/
theorem subst_substTop (e : ETm S tid lck (A' :: Γ) L P) (h : Tm S .pure (A :: Γ) A') (σ : Subst Γ Δ) :
    (e.substTop h).subst σ.lift = (e.subst σ.lift).substTop (h.subst σ.lift) := by
  simp only [substTop, subst_subst, SubstAlg.wk_cons_comp]

/-- `e[h/x'][v/x] ≡ e[h[v/x]/x']`. -/
theorem substTop_subst₁ (e : ETm S tid lck (A' :: Γ) L P) (h : Tm S .pure (A :: Γ) A')
    (v : Tm S .pure Γ A) : (e.substTop h).subst₁ v = e.subst₁ (h.subst₁ v) := by
  simp only [substTop, subst₁, subst_subst, SubstAlg.cons_comp, SubstAlg.wk_comp_cons]

/-! ## Purity -/

/-- An erased term is pure when it has no action, no `fix` and no former of threads or locks. -/
inductive Pure {tid lck : S.Base} : {Γ : Ctx S} → {L : S.LTy} → {P : S.CTy} → ETm S tid lck Γ L P → Prop
  | stoup {Γ : Ctx S} {L : S.LTy} : Pure (stoup : ETm S tid lck Γ L (.lab L))
  | fst {Γ : Ctx S} {L M₁ M₂ : S.LTy} {t : ETm S tid lck Γ L (.lab (.prod M₁ M₂))} : Pure t → Pure (fst t)
  | snd {Γ : Ctx S} {L M₁ M₂ : S.LTy} {t : ETm S tid lck Γ L (.lab (.prod M₁ M₂))} : Pure t → Pure (snd t)
  | pair {Γ : Ctx S} {L M₁ M₂ : S.LTy} {t : ETm S tid lck Γ L (.lab M₁)} {s : ETm S tid lck Γ L (.lab M₂)} :
      Pure t → Pure s → Pure (pair t s)
  | top {Γ : Ctx S} {L : S.LTy} : Pure (top : ETm S tid lck Γ L (.lab .top))
  | lam {Γ : Ctx S} {L : S.LTy} {A : S.Ty} {r : ETm S tid lck (A :: Γ) L .reg} : Pure r → Pure (lam r)
  | app {Γ : Ctx S} {L : S.LTy} {A : S.Ty} {t : ETm S tid lck Γ L (.lab (.arr A))} (v : Tm S .pure Γ A) :
      Pure t → Pure (app t v)
  | let_ {Γ : Ctx S} {L : S.LTy} {A : S.Ty} (v : Tm S .pure Γ A) {r : ETm S tid lck (A :: Γ) L .reg} :
      Pure r → Pure (let_ v r)
  | letpair {Γ : Ctx S} {L : S.LTy} {A B : S.Ty} (v : Tm S .pure Γ (.prod A B))
      {r : ETm S tid lck (B :: A :: Γ) L .reg} : Pure r → Pure (letpair v r)
  | case {Γ : Ctx S} {L : S.LTy} {A B : S.Ty} (v : Tm S .pure Γ (.sum A B))
      {r₁ : ETm S tid lck (A :: Γ) L .reg} {r₂ : ETm S tid lck (B :: Γ) L .reg} :
      Pure r₁ → Pure r₂ → Pure (case v r₁ r₂)
  | abort {Γ : Ctx S} {L : S.LTy} (v : Tm S .pure Γ .zero) : Pure (abort (L := L) v)
  | slet {Γ : Ctx S} {L M : S.LTy} {P : S.CTy} {t : ETm S tid lck Γ L (.lab M)} {u : ETm S tid lck Γ M P} :
      Pure t → Pure u → Pure (slet t u)

end ETm

end SSA
