module

public import Silmaril.SSA.Krishnaswami.Lab.Syntax.Thms
public import Silmaril.SSA.Krishnaswami.Iter.SubstLemmas.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Lab.SubstLemmas

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Lab/SubstLemmas.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# λ_lab: the algebra of renaming, substitution and stoup substitution

Identities (syntactic identity `≡` of proofs.md §0.1) between label terms and regions.  They are
the "standard facts" of proofs.md §0.4 for λ_lab, used by the derived rules of proofs.md §2.2 and
by the syntactic results of proofs.md §6.

* `SubstAlg.*`: identities between pure substitutions, and the corresponding identities for
  λ_iter terms (`SubstAlg.tm_*`) that are not in `SSA/Iter/SubstLemmas.lean`.  They are kept in
  the namespace `SubstAlg` so that they cannot clash with names added to that file.
* `LTm.ren_id`, `LTm.ren_ren`, `LTm.subst_ofRen`, `LTm.subst_id`, `LTm.subst_ren`,
  `LTm.ren_subst`, `LTm.subst_subst`: renamings and substitutions of value variables compose.
* Single substitutions: `LTm.subst₁_wk`, `LTm.ren_subst₁`, `LTm.subst_subst₁`, and the same for
  `subst₂`, `Subst.pair` and `substTop`, the shapes that occur in the rules of `SSA/Lab/Eqv.lean`.
* Stoup substitution: `LTm.ren_ssubst`, `LTm.subst_ssubst`, `LTm.ssubst_ssubst`,
  `LTm.ssubst_stoup`, `LTm.stoup_ssubst`.
* Purity is preserved by all three operations: `LTm.Pure.ren`, `LTm.Pure.subst`,
  `LTm.Pure.ssubst`.
-/

@[expose] public section

namespace SSA

variable {S : Sig}

/-! ## Identities between substitutions -/

namespace SubstAlg

variable {Γ Δ Θ : Ctx S} {A B C A' : S.Ty} {ε : Eff}

theorem id_comp (σ : Subst Γ Δ) : (Subst.id Γ).comp σ = σ := by
  funext A x; simp [Subst.comp, Subst.id, Tm.subst]

theorem comp_id (σ : Subst Γ Δ) : σ.comp (Subst.id Δ) = σ := by
  funext A x; simp [Subst.comp]

theorem comp_assoc {Ξ : Ctx S} (σ : Subst Γ Δ) (τ : Subst Δ Θ) (υ : Subst Θ Ξ) :
    (σ.comp τ).comp υ = σ.comp (τ.comp υ) := by
  funext A x; simp [Subst.comp, Tm.subst_subst]

theorem renL_eq_comp (ρ : Ren Γ Δ) (σ : Subst Δ Θ) :
    Subst.renL ρ σ = (Subst.ofRen ρ).comp σ := by
  funext A x; simp [Subst.comp, Subst.renL, Subst.ofRen, Tm.subst]

theorem renR_eq_comp (σ : Subst Γ Δ) (ρ : Ren Δ Θ) :
    Subst.renR σ ρ = σ.comp (Subst.ofRen ρ) := by
  funext A x; simp [Subst.comp, Subst.renR, Tm.subst_ofRen]

theorem ofRen_id : Subst.ofRen (Ren.id Γ) = Subst.id Γ := rfl

theorem ofRen_wk : Subst.ofRen (Ren.wk (A := A)) = (Subst.wk : Subst Γ (A :: Γ)) := rfl

theorem ofRen_wk_wk :
    Subst.ofRen ((Ren.wk (A := A)).comp (Ren.wk (A := B))) = (Subst.wk₂ : Subst Γ (B :: A :: Γ)) :=
  proof_ofRen_wk_wk

theorem renR_cons (σ : Subst Γ Δ) (v : Tm S .pure Δ A) (ρ : Ren Δ Θ) :
    Subst.renR (σ.cons v) ρ = (Subst.renR σ ρ).cons (v.ren ρ) := by
  funext B x; cases x <;> rfl

theorem renL_lift_cons (ρ : Ren Γ Δ) (σ : Subst Δ Θ) (v : Tm S .pure Θ A) :
    Subst.renL ρ.lift (σ.cons v) = (Subst.renL ρ σ).cons v := by
  funext B x; cases x <;> rfl

theorem cons_comp (σ : Subst Γ Δ) (v : Tm S .pure Δ A) (τ : Subst Δ Θ) :
    (σ.cons v).comp τ = (σ.comp τ).cons (v.subst τ) := by
  funext B x; cases x <;> rfl

theorem lift_comp_cons (σ : Subst Γ Δ) (τ : Subst Δ Θ) (v : Tm S .pure Θ A) :
    σ.lift.comp (τ.cons v) = (σ.comp τ).cons v :=
  proof_lift_comp_cons σ τ v

theorem wk_comp_cons (σ : Subst Γ Δ) (v : Tm S .pure Δ A) : Subst.wk.comp (σ.cons v) = σ := by
  funext B x; simp [Subst.comp, Subst.wk, Subst.cons, Tm.subst]

theorem wk_comp_lift (σ : Subst Γ Δ) :
    Subst.wk.comp (σ.lift (A := A)) = Subst.renR σ Ren.wk := by
  funext B x; simp [Subst.comp, Subst.wk, Subst.lift, Subst.renR, Tm.subst]

theorem comp_wk (σ : Subst Γ Δ) : σ.comp (Subst.wk (A := A)) = Subst.renR σ Ren.wk := by
  rw [renR_eq_comp]; rfl

theorem lift_eq_cons (σ : Subst Γ Δ) :
    σ.lift (A := A) = (Subst.renR σ Ren.wk).cons (.var .z) := by
  funext B x; cases x <;> rfl

/-! The identities behind the commutation of renaming and substitution with the single
substitutions that occur in the rules. -/

theorem renR_cons_id (v : Tm S .pure Γ A) (ρ : Ren Γ Δ) :
    Subst.renR ((Subst.id Γ).cons v) ρ = Subst.renL ρ.lift ((Subst.id Δ).cons (v.ren ρ)) := by
  funext B x; cases x <;> rfl

theorem renR_cons_cons_id (v : Tm S .pure Γ A) (w : Tm S .pure Γ B) (ρ : Ren Γ Δ) :
    Subst.renR (((Subst.id Γ).cons v).cons w) ρ
      = Subst.renL ρ.lift.lift (((Subst.id Δ).cons (v.ren ρ)).cons (w.ren ρ)) :=
  proof_renR_cons_cons_id v w ρ

theorem renR_pair (ρ : Ren Γ Δ) :
    Subst.renR (Subst.pair (A := A) (B := B)) ρ.lift.lift = Subst.renL ρ.lift Subst.pair := by
  funext C x; cases x <;> rfl

theorem renR_wk_cons (h : Tm S .pure (A :: Γ) A') (ρ : Ren Γ Δ) :
    Subst.renR (Subst.wk.cons h) ρ.lift = Subst.renL ρ.lift (Subst.wk.cons (h.ren ρ.lift)) := by
  funext C x; cases x <;> rfl

theorem cons_id_comp (v : Tm S .pure Γ A) (σ : Subst Γ Δ) :
    ((Subst.id Γ).cons v).comp σ = σ.lift.comp ((Subst.id Δ).cons (v.subst σ)) := by
  rw [cons_comp, lift_comp_cons, id_comp, comp_id]

theorem cons_cons_id_comp (v : Tm S .pure Γ A) (w : Tm S .pure Γ B) (σ : Subst Γ Δ) :
    (((Subst.id Γ).cons v).cons w).comp σ
      = σ.lift.lift.comp (((Subst.id Δ).cons (v.subst σ)).cons (w.subst σ)) := by
  rw [cons_comp, cons_comp, lift_comp_cons, lift_comp_cons, id_comp, comp_id]

theorem subst_wk₂ (a : Tm S ε Γ C) : a.subst (Subst.wk₂ (A := A) (B := B)) = a.wk.wk :=
  proof_subst_wk₂ a

theorem pair_comp (σ : Subst Γ Δ) :
    (Subst.pair (A := A) (B := B)).comp σ.lift.lift = σ.lift.comp Subst.pair :=
  proof_pair_comp σ

theorem wk_cons_comp (h : Tm S .pure (A :: Γ) A') (σ : Subst Γ Δ) :
    (Subst.wk.cons h).comp σ.lift = σ.lift.comp (Subst.wk.cons (h.subst σ.lift)) := by
  rw [cons_comp, lift_comp_cons, wk_comp_lift, comp_wk]

/-! ### Consequences for λ_iter terms -/

theorem tm_subst_wk (a : Tm S ε Γ B) : a.subst (Subst.wk (A := A)) = a.wk :=
  Tm.subst_ofRen a Ren.wk

/-- `a.wk` commutes with a renaming lifted under the new variable. -/
theorem tm_wk_ren_lift (a : Tm S ε Γ B) (ρ : Ren Γ Δ) :
    (a.wk (B := A)).ren ρ.lift = (a.ren ρ).wk := by
  simp only [Tm.wk, Tm.ren_ren]; rfl

theorem tm_wk_subst_lift (a : Tm S ε Γ B) (σ : Subst Γ Δ) :
    (a.wk (B := A)).subst σ.lift = (a.subst σ).wk := by
  simp only [Tm.wk, Tm.subst_ren, Tm.ren_subst]; rfl

theorem tm_ren_subst₂ (e : Tm S ε (B :: A :: Γ) C) (v : Tm S .pure Γ A) (w : Tm S .pure Γ B)
    (ρ : Ren Γ Δ) :
    (e.subst₂ v w).ren ρ = (e.ren ρ.lift.lift).subst₂ (v.ren ρ) (w.ren ρ) := by
  simp only [Tm.subst₂, Tm.ren_subst, Tm.subst_ren, renR_cons_cons_id]

theorem tm_ren_subst_pair (e : Tm S ε (.prod A B :: Γ) C) (ρ : Ren Γ Δ) :
    (e.subst Subst.pair).ren ρ.lift.lift = (e.ren ρ.lift).subst Subst.pair := by
  simp only [Tm.ren_subst, Tm.subst_ren, renR_pair]

theorem tm_ren_substTop (e : Tm S ε (A' :: Γ) C) (h : Tm S .pure (A :: Γ) A') (ρ : Ren Γ Δ) :
    (e.substTop h).ren ρ.lift = (e.ren ρ.lift).substTop (h.ren ρ.lift) := by
  simp only [Tm.substTop, Tm.ren_subst, Tm.subst_ren, renR_wk_cons]

theorem tm_subst_subst₂ (e : Tm S ε (B :: A :: Γ) C) (v : Tm S .pure Γ A) (w : Tm S .pure Γ B)
    (σ : Subst Γ Δ) :
    (e.subst₂ v w).subst σ = (e.subst σ.lift.lift).subst₂ (v.subst σ) (w.subst σ) := by
  simp only [Tm.subst₂, Tm.subst_subst, cons_cons_id_comp]

theorem tm_subst_subst_pair (e : Tm S ε (.prod A B :: Γ) C) (σ : Subst Γ Δ) :
    (e.subst Subst.pair).subst σ.lift.lift = (e.subst σ.lift).subst Subst.pair := by
  simp only [Tm.subst_subst, pair_comp]

theorem tm_subst_substTop (e : Tm S ε (A' :: Γ) C) (h : Tm S .pure (A :: Γ) A') (σ : Subst Γ Δ) :
    (e.substTop h).subst σ.lift = (e.subst σ.lift).substTop (h.subst σ.lift) := by
  simp only [Tm.substTop, Tm.subst_subst, wk_cons_comp]

end SubstAlg

namespace LTm

variable {Γ Δ Θ : Ctx S} {L L₀ L₁ M : S.LTy} {P : S.CTy} {A B A' : S.Ty}

/-! ## Renaming and substitution compose -/

@[simp]
theorem ren_id (t : LTm S Γ L P) : t.ren (Ren.id Γ) = t :=
  proof_ren_id t

theorem ren_ren (t : LTm S Γ L P) (ρ : Ren Γ Δ) (ρ' : Ren Δ Θ) :
    (t.ren ρ).ren ρ' = t.ren (ρ.comp ρ') :=
  proof_ren_ren t ρ ρ'

theorem subst_ofRen (t : LTm S Γ L P) (ρ : Ren Γ Δ) : t.subst (Subst.ofRen ρ) = t.ren ρ :=
  proof_subst_ofRen t ρ

@[simp]
theorem subst_id (t : LTm S Γ L P) : t.subst (Subst.id Γ) = t :=
  proof_subst_id t

theorem subst_ren (t : LTm S Γ L P) (ρ : Ren Γ Δ) (σ : Subst Δ Θ) :
    (t.ren ρ).subst σ = t.subst (Subst.renL ρ σ) :=
  proof_subst_ren t ρ σ

theorem ren_subst (t : LTm S Γ L P) (σ : Subst Γ Δ) (ρ : Ren Δ Θ) :
    (t.subst σ).ren ρ = t.subst (Subst.renR σ ρ) := by
  induction t generalizing Δ Θ <;>
    simp_all [LTm.subst, LTm.ren, Tm.ren_subst, Subst.lift_renR]

theorem subst_subst (t : LTm S Γ L P) (σ : Subst Γ Δ) (τ : Subst Δ Θ) :
    (t.subst σ).subst τ = t.subst (σ.comp τ) :=
  proof_subst_subst t σ τ

/-- Substituting weakening is weakening. -/
theorem subst_wk (t : LTm S Γ L P) : t.subst (Subst.wk (A := A)) = t.wk :=
  subst_ofRen t Ren.wk

/-! ## Weakening -/

/-- The stoup variable is not affected by renaming. -/
@[simp]
theorem ren_stoup (ρ : Ren Γ Δ) : (stoup : LTm S Γ L (.lab L)).ren ρ = stoup :=
  proof_ren_stoup ρ

/-- The stoup variable is not affected by substitution of values. -/
@[simp]
theorem subst_stoup (σ : Subst Γ Δ) : (stoup : LTm S Γ L (.lab L)).subst σ = stoup :=
  proof_subst_stoup σ

/-- `t.wk` commutes with a renaming lifted under the new variable. -/
theorem wk_ren_lift (t : LTm S Γ L P) (ρ : Ren Γ Δ) :
    (t.wk (B := A)).ren ρ.lift = (t.ren ρ).wk := by
  simp only [wk, ren_ren]; rfl

/-- `t.wk` commutes with a substitution lifted under the new variable. -/
theorem wk_subst_lift (t : LTm S Γ L P) (σ : Subst Γ Δ) :
    (t.wk (B := A)).subst σ.lift = (t.subst σ).wk := by
  simp only [wk, subst_ren, ren_subst]; rfl

/-- Weakening under a binder, after weakening, is weakening twice. -/
theorem wk_wk₁ (t : LTm S Γ L P) : (t.wk (B := A)).wk₁ (C := B) = t.wk.wk :=
  wk_ren_lift t Ren.wk

/-- Weakening twice is renaming along the composite weakening. -/
theorem wk_wk (t : LTm S Γ L P) :
    (t.wk (B := A)).wk (B := B) = t.ren (Ren.wk.comp Ren.wk) :=
  ren_ren t Ren.wk Ren.wk

/-! ## Single substitutions -/

/-- Weakening and then substituting for the new variable does nothing. -/
@[simp]
theorem subst₁_wk (t : LTm S Γ L P) (v : Tm S .pure Γ A) : t.wk.subst₁ v = t :=
  proof_subst₁_wk t v

/-- Weakening twice and then substituting for the two new variables does nothing. -/
@[simp]
theorem subst₂_wk_wk (t : LTm S Γ L P) (v : Tm S .pure Γ A) (w : Tm S .pure Γ B) :
    t.wk.wk.subst₂ v w = t :=
  proof_subst₂_wk_wk t v w

/-- `t[(x, y)/w] ≡ t` when `w` is not free in `t`. -/
@[simp]
theorem subst_pair_wk (t : LTm S Γ L P) :
    t.wk.subst (Subst.pair (A := A) (B := B)) = t.wk.wk :=
  proof_subst_pair_wk t

/-- `t[h/x'] ≡ t` when `x'` is not free in `t`. -/
@[simp]
theorem substTop_wk (t : LTm S Γ L P) (h : Tm S .pure (A :: Γ) A') : t.wk.substTop h = t.wk :=
  proof_substTop_wk t h

/-- `e[x/x'] ≡ e`. -/
@[simp]
theorem substTop_var (e : LTm S (A :: Γ) L P) : e.substTop (.var .z) = e :=
  proof_substTop_var e

/-- `substTop` is weakening under the binder followed by a single substitution. -/
theorem substTop_eq (e : LTm S (A' :: Γ) L P) (h : Tm S .pure (A :: Γ) A') :
    e.substTop h = e.wk₁.subst₁ h :=
  proof_substTop_eq e h

/-- `e.wk₁[x/x'] ≡ e`: weakening under the binder and then identifying the two newest
variables does nothing. -/
@[simp]
theorem wk₁_subst₁_var (e : LTm S (A :: Γ) L P) : e.wk₁.subst₁ (.var .z) = e :=
  proof_wk₁_subst₁_var e

/-- Substituting weakening under a binder is weakening under the binder. -/
theorem subst_wk_lift (e : LTm S (A :: Γ) L P) :
    e.subst (Subst.wk (A := B)).lift = e.wk₁ := by
  rw [← SubstAlg.ofRen_wk, Subst.lift_ofRen, subst_ofRen]

/-- A substitution under a binder ignores what it assigns to a variable that was just added by
weakening under the binder. -/
theorem wk₁_subst_lift_cons (e : LTm S (A :: Γ) L P) (σ : Subst Γ Δ) (h : Tm S .pure Δ B) :
    e.wk₁.subst (σ.cons h).lift = e.subst σ.lift := by
  simp only [wk₁, subst_ren]
  congr 1
  funext C x; cases x <;> rfl

/-- Renaming commutes with a single substitution. -/
theorem ren_subst₁ (e : LTm S (A :: Γ) L P) (v : Tm S .pure Γ A) (ρ : Ren Γ Δ) :
    (e.subst₁ v).ren ρ = (e.ren ρ.lift).subst₁ (v.ren ρ) := by
  simp only [subst₁, ren_subst, subst_ren, SubstAlg.renR_cons_id]

/-- Substitution commutes with a single substitution. -/
theorem subst_subst₁ (e : LTm S (A :: Γ) L P) (v : Tm S .pure Γ A) (σ : Subst Γ Δ) :
    (e.subst₁ v).subst σ = (e.subst σ.lift).subst₁ (v.subst σ) := by
  simp only [subst₁, subst_subst, SubstAlg.cons_id_comp]

/-- Renaming commutes with a double substitution. -/
theorem ren_subst₂ (e : LTm S (B :: A :: Γ) L P) (v : Tm S .pure Γ A) (w : Tm S .pure Γ B)
    (ρ : Ren Γ Δ) :
    (e.subst₂ v w).ren ρ = (e.ren ρ.lift.lift).subst₂ (v.ren ρ) (w.ren ρ) := by
  simp only [subst₂, ren_subst, subst_ren, SubstAlg.renR_cons_cons_id]

/-- Substitution commutes with a double substitution. -/
theorem subst_subst₂ (e : LTm S (B :: A :: Γ) L P) (v : Tm S .pure Γ A) (w : Tm S .pure Γ B)
    (σ : Subst Γ Δ) :
    (e.subst₂ v w).subst σ = (e.subst σ.lift.lift).subst₂ (v.subst σ) (w.subst σ) := by
  simp only [subst₂, subst_subst, SubstAlg.cons_cons_id_comp]

/-- Renaming commutes with `[(x, y)/w]`. -/
theorem ren_subst_pair (e : LTm S (.prod A B :: Γ) L P) (ρ : Ren Γ Δ) :
    (e.subst Subst.pair).ren ρ.lift.lift = (e.ren ρ.lift).subst Subst.pair := by
  simp only [ren_subst, subst_ren, SubstAlg.renR_pair]

/-- Substitution commutes with `[(x, y)/w]`. -/
theorem subst_subst_pair (e : LTm S (.prod A B :: Γ) L P) (σ : Subst Γ Δ) :
    (e.subst Subst.pair).subst σ.lift.lift = (e.subst σ.lift).subst Subst.pair := by
  simp only [subst_subst, SubstAlg.pair_comp]

/-- Renaming commutes with `substTop`. -/
theorem ren_substTop (e : LTm S (A' :: Γ) L P) (h : Tm S .pure (A :: Γ) A') (ρ : Ren Γ Δ) :
    (e.substTop h).ren ρ.lift = (e.ren ρ.lift).substTop (h.ren ρ.lift) := by
  simp only [substTop, ren_subst, subst_ren, SubstAlg.renR_wk_cons]

/-- Substitution commutes with `substTop`. -/
theorem subst_substTop (e : LTm S (A' :: Γ) L P) (h : Tm S .pure (A :: Γ) A') (σ : Subst Γ Δ) :
    (e.substTop h).subst σ.lift = (e.subst σ.lift).substTop (h.subst σ.lift) := by
  simp only [substTop, subst_subst, SubstAlg.wk_cons_comp]

/-- `e[h/x'][v/x] ≡ e[h[v/x]/x']`. -/
theorem substTop_subst₁ (e : LTm S (A' :: Γ) L P) (h : Tm S .pure (A :: Γ) A')
    (v : Tm S .pure Γ A) : (e.substTop h).subst₁ v = e.subst₁ (h.subst₁ v) := by
  simp only [substTop, subst₁, subst_subst, SubstAlg.cons_comp, SubstAlg.wk_comp_cons]

/-- `e[(x, y)/w][v/x, w'/y] ≡ e[(v, w')/w]`. -/
theorem subst_pair_subst₂ (e : LTm S (.prod A B :: Γ) L P) (v : Tm S .pure Γ A)
    (w : Tm S .pure Γ B) : (e.subst Subst.pair).subst₂ v w = e.subst₁ (.pair v w) :=
  proof_subst_pair_subst₂ e v w

/-! ## Stoup substitution -/

/-- `k[θ/k] ≡ θ`. -/
@[simp]
theorem stoup_ssubst (θ : Lbl S Γ L₀ L) : (stoup : LTm S Γ L (.lab L)).ssubst θ = θ :=
  proof_stoup_ssubst θ

/-- `u[k/k] ≡ u`. -/
@[simp]
theorem ssubst_stoup (u : LTm S Γ L P) : u.ssubst stoup = u :=
  proof_ssubst_stoup u

/-- Renaming commutes with stoup substitution. -/
theorem ren_ssubst (u : LTm S Γ L P) (θ : Lbl S Γ L₀ L) (ρ : Ren Γ Δ) :
    (u.ssubst θ).ren ρ = (u.ren ρ).ssubst (θ.ren ρ) := by
  induction u generalizing Δ L₀ <;> simp_all [ssubst, LTm.ren, wk_ren_lift]

/-- Substitution of values commutes with stoup substitution. -/
theorem subst_ssubst (u : LTm S Γ L P) (θ : Lbl S Γ L₀ L) (σ : Subst Γ Δ) :
    (u.ssubst θ).subst σ = (u.subst σ).ssubst (θ.subst σ) := by
  induction u generalizing Δ L₀ <;> simp_all [ssubst, LTm.subst, wk_subst_lift]

/-- Weakening commutes with stoup substitution. -/
theorem wk_ssubst (u : LTm S Γ L P) (θ : Lbl S Γ L₀ L) :
    (u.ssubst θ).wk (B := A) = u.wk.ssubst θ.wk :=
  ren_ssubst u θ Ren.wk

/-- Stoup substitution is associative: `u[t/k][θ/k₀] ≡ u[t[θ/k₀]/k]`. -/
theorem ssubst_ssubst (u : LTm S Γ L P) (t : Lbl S Γ L₁ L) (θ : Lbl S Γ L₀ L₁) :
    (u.ssubst t).ssubst θ = u.ssubst (t.ssubst θ) := by
  induction u generalizing L₀ L₁ <;> simp_all [ssubst, wk_ssubst]

/-- A single value substitution commutes with stoup substitution, when the value variable is
not free in the label term: `u[θ/k][v/x] ≡ u[v/x][θ/k]`. -/
theorem ssubst_wk_subst₁ (u : LTm S (A :: Γ) L P) (θ : Lbl S Γ L₀ L) (v : Tm S .pure Γ A) :
    (u.ssubst θ.wk).subst₁ v = (u.subst₁ v).ssubst θ := by
  rw [subst₁, subst_ssubst]; exact congrArg _ (subst₁_wk θ v)

/-- The same for a double substitution. -/
theorem ssubst_wk_subst₂ (u : LTm S (B :: A :: Γ) L P) (θ : Lbl S Γ L₀ L) (v : Tm S .pure Γ A)
    (w : Tm S .pure Γ B) : (u.ssubst θ.wk.wk).subst₂ v w = (u.subst₂ v w).ssubst θ := by
  rw [subst₂, subst_ssubst]; exact congrArg _ (subst₂_wk_wk θ v w)

/-- The same for `[(x, y)/w]`. -/
theorem ssubst_wk_subst_pair (u : LTm S (.prod A B :: Γ) L P) (θ : Lbl S Γ L₀ L) :
    (u.ssubst θ.wk).subst Subst.pair = (u.subst Subst.pair).ssubst θ.wk.wk := by
  rw [subst_ssubst, subst_pair_wk]

/-- The same for `substTop`. -/
theorem ssubst_wk_substTop (u : LTm S (A' :: Γ) L P) (θ : Lbl S Γ L₀ L)
    (h : Tm S .pure (A :: Γ) A') :
    (u.ssubst θ.wk).substTop h = (u.substTop h).ssubst θ.wk := by
  rw [substTop, subst_ssubst]; exact congrArg _ (substTop_wk θ h)

/-- Weakening under a binder commutes with stoup substitution by a weakened label term. -/
theorem ssubst_wk_wk₁ (u : LTm S (A :: Γ) L P) (θ : Lbl S Γ L₀ L) :
    (u.ssubst θ.wk).wk₁ (C := B) = u.wk₁.ssubst θ.wk.wk := by
  rw [wk₁, ren_ssubst, wk_ren_lift]

/-- A renaming under a binder commutes with stoup substitution by a weakened label term. -/
theorem ssubst_wk_ren_lift (u : LTm S (A :: Γ) L P) (θ : Lbl S Γ L₀ L) (ρ : Ren Γ Δ) :
    (u.ssubst θ.wk).ren ρ.lift = (u.ren ρ.lift).ssubst (θ.ren ρ).wk := by
  rw [ren_ssubst, wk_ren_lift]

/-- A substitution under a binder commutes with stoup substitution by a weakened label term. -/
theorem ssubst_wk_subst_lift (u : LTm S (A :: Γ) L P) (θ : Lbl S Γ L₀ L) (σ : Subst Γ Δ) :
    (u.ssubst θ.wk).subst σ.lift = (u.subst σ.lift).ssubst (θ.subst σ).wk := by
  rw [subst_ssubst, wk_subst_lift]

/-! ## Purity -/

/-- Renaming preserves purity. -/
theorem Pure.ren {u : LTm S Γ L P} (h : u.Pure) (ρ : Ren Γ Δ) : (u.ren ρ).Pure :=
  Pure.proof_ren h ρ

/-- Substitution of values preserves purity. -/
theorem Pure.subst {u : LTm S Γ L P} (h : u.Pure) (σ : Subst Γ Δ) : (u.subst σ).Pure :=
  Pure.proof_subst h σ

/-- Stoup substitution of a pure label term into a pure term is pure. -/
theorem Pure.ssubst {u : LTm S Γ L P} (h : u.Pure) {θ : Lbl S Γ L₀ L} (hθ : θ.Pure) :
    (u.ssubst θ).Pure :=
  Pure.proof_ssubst h hθ

end LTm

end SSA
