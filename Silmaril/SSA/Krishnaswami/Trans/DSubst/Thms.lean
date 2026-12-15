module

public import Silmaril.SSA.Krishnaswami.Trans.DSubst.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Trans.DSubst

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Trans/DSubst.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

variable {S : Sig}

namespace LTm

variable {Γ Δ : Ctx S} {L M : S.LTy} {P : S.CTy} {A B A' : S.Ty}

/-! ## Renaming -/

/-- `D` commutes with renaming of the value variables. -/
theorem D_ren (u : LTm S Γ L P) (ρ : Ren Γ Δ) : D (u.ren ρ) = (D u).ren (P.extRen ρ) :=
  proof_D_ren u ρ

/-- `D⟦r[ρ]⟧ ≡ D⟦r⟧[ρ]` for a region. -/
theorem D_ren_reg (r : Reg S Γ L) (ρ : Ren Γ Δ) : D (r.ren ρ) = (D r).ren ρ :=
  D_ren r ρ

/-- `D_y⟦t[ρ]⟧ ≡ D_y⟦t⟧[ρ]` for a label term: the renaming acts under `y`. -/
theorem D_ren_lbl (t : Lbl S Γ L M) (ρ : Ren Γ Δ) : D (t.ren ρ) = (D t).ren ρ.lift :=
  D_ren t ρ

/-- `D` of a weakened region. -/
theorem D_wk (r : Reg S Γ L) : D (r.wk (B := B)) = (D r).wk :=
  D_ren r _

/-- `D` of a region weakened under a binder. -/
theorem D_wk₁ (r : Reg S (A :: Γ) L) : D (r.wk₁ (C := B)) = (D r).wk₁ :=
  D_ren r _

/-- `D_y` of a weakened label term: the new variable is inserted below `y`. -/
theorem D_wk_lbl (t : Lbl S Γ L M) : D (t.wk (B := B)) = (D t).wk₁ :=
  D_ren t _

/-- `D_y` of a label term weakened twice. -/
theorem D_wk_wk_lbl (t : Lbl S Γ L M) : D (t.wk (B := A).wk (B := B)) = (D t).wk₁₂ := by
  rw [D_wk_lbl, D_wk_lbl, Tm.wk₁_wk₁]

/-! ## Substitution of values -/

/-- `D` commutes with substitution of values (proofs.md 4.3). -/
theorem D_subst (u : LTm S Γ L P) (σ : Subst Γ Δ) :
    D (u.subst σ) = (D u).subst (P.extSubst σ) :=
  proof_D_subst u σ

/-- `D⟦r[σ]⟧ ≡ D⟦r⟧[σ]` for a region. -/
theorem D_subst_reg (r : Reg S Γ L) (σ : Subst Γ Δ) : D (r.subst σ) = (D r).subst σ :=
  D_subst r σ

/-- `D_y⟦t[σ]⟧ ≡ D_y⟦t⟧[σ]` for a label term: the substitution acts under `y`. -/
theorem D_subst_lbl (t : Lbl S Γ L M) (σ : Subst Γ Δ) : D (t.subst σ) = (D t).subst σ.lift :=
  D_subst t σ

/-- `D⟦r[v/x]⟧ ≡ D⟦r⟧[v/x]` (proofs.md 4.3). -/
theorem D_subst₁ (r : Reg S (A :: Γ) L) (v : Tm S .pure Γ A) :
    D (r.subst₁ v) = (D r).subst₁ v :=
  D_subst r _

/-- `D_y⟦t[v/x]⟧ ≡ D_y⟦t⟧[v/x]` (proofs.md 4.3): the substitution acts under `y`. -/
theorem D_subst₁_lbl (t : Lbl S (A :: Γ) L M) (v : Tm S .pure Γ A) :
    D (t.subst₁ v) = (D t).subst ((Subst.id Γ).cons v).lift :=
  D_subst t _

/-- `D⟦r[v/x, w/y]⟧ ≡ D⟦r⟧[v/x, w/y]`. -/
theorem D_subst₂ (r : Reg S (B :: A :: Γ) L) (v : Tm S .pure Γ A) (w : Tm S .pure Γ B) :
    D (r.subst₂ v w) = (D r).subst₂ v w :=
  D_subst r _

/-- `D⟦r[(x, y)/w]⟧ ≡ D⟦r⟧[(x, y)/w]`. -/
theorem D_subst_pair (r : Reg S (.prod A B :: Γ) L) :
    D (r.subst Subst.pair) = (D r).subst Subst.pair :=
  D_subst r _

/-- `D⟦r[h/x']⟧ ≡ D⟦r⟧[h/x']`. -/
theorem D_substTop (r : Reg S (A' :: Γ) L) (h : Tm S .pure (A :: Γ) A') :
    D (r.substTop h) = (D r).substTop h :=
  D_subst r _

/-! ## Purity -/

/-- proofs.md 4.3: the translation of a pure label term or region is pure, that is, it is the
subsumption of a pure λ_iter term. -/
theorem Pure.D {u : LTm S Γ L P} (h : u.Pure) :
    ∃ w : Tm S .pure (P.ext Γ) L.erase, LTm.D u = w.up :=
  Pure.proof_D h

/-- The translation of a pure region is the subsumption of a pure λ_iter term. -/
theorem Pure.D_reg {r : Reg S Γ L} (h : r.Pure) :
    ∃ w : Tm S .pure Γ L.erase, LTm.D r = w.up :=
  h.D

/-- The translation of a pure label term is the subsumption of a pure λ_iter term. -/
theorem Pure.D_lbl {t : Lbl S Γ L M} (h : t.Pure) :
    ∃ w : Tm S .pure (M.erase :: Γ) L.erase, LTm.D t = w.up :=
  h.D

end LTm

end SSA
