module

public import Silmaril.SSA.Krishnaswami.Conc.Subst.Thms
public import Silmaril.SSA.Krishnaswami.Iter.SubstLemmas.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Conc.MetaTerm

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaTerm.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Renaming and substitution in the terms with threads: the algebra (notes/concurrent/theorems.md 6.1)

The identities between terms that the syntactic properties (S2), (S3) and (S4) use.

* `Model.substEnv_ofRen`, `Model.substEnv_comp`: the map of environments of a renaming read as a
  substitution, and of a composite.
* `Assn.substS_ofRen`, `Assn.substS_substS`; `FmlIn.subst_ofRen`, `FmlIn.subst_subst`: the same for an
  assertion and for a formula, which are reindexed.
* `CTm.subst_ofRen`: a renaming is a substitution.  `CTm.subst_subst`: substitutions compose.
* `CTm.subst_wk`: `t.wk[σ↑] = t[σ].wk`.
* `CTm.ssubst_subst`, `CTm.ssubst_wk`: substitution for the stoup commutes with a substitution of
  values and with weakening.
-/

@[expose] public section

namespace SSA

open Nom

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W}

namespace Model

variable (I)

/-- The map of environments of a renaming, read as a substitution. -/
theorem substEnv_ofRen {Γ Δ : Ctx S} (ρ : Ren Γ Δ) (δ : I.env Δ) :
    I.substEnv (Subst.ofRen ρ) δ = I.renEnv ρ δ :=
  proof_substEnv_ofRen I ρ δ

/-- The map of environments of a composite. -/
theorem substEnv_comp {Γ Δ Θ : Ctx S} (σ : Subst Γ Δ) (τ : Subst Δ Θ) (θ : I.env Θ) :
    I.substEnv (σ.comp τ) θ = I.substEnv σ (I.substEnv τ θ) :=
  proof_substEnv_comp I σ τ θ

end Model

theorem Assn.substS_ofRen {Γ Δ : Ctx S} (P : Assn I Γ) (ρ : Ren Γ Δ) :
    P.substS (Subst.ofRen ρ) = P.ren ρ :=
  Assn.proof_substS_ofRen P ρ

theorem Assn.substS_substS {Γ Δ Θ : Ctx S} (P : Assn I Γ) (σ : Subst Γ Δ) (τ : Subst Δ Θ) :
    (P.substS σ).substS τ = P.substS (σ.comp τ) :=
  Assn.proof_substS_substS P σ τ

variable {T : ThrModel I}

/-- Formulas over a context are equal when they are the same closed formula at each
environment, and have the same level. -/
theorem FmlIn.ext' {Γ : Ctx S} {Q Q' : FmlIn T Γ} (h : ∀ γ, Q.at γ = Q'.at γ)
    (hl : Q.lv = Q'.lv) : Q = Q' :=
  FmlIn.proof_ext' h hl

theorem FmlIn.subst_ofRen {Γ Δ : Ctx S} (Q : FmlIn T Γ) (ρ : Ren Γ Δ) :
    Q.subst (Subst.ofRen ρ) = Q.ren ρ :=
  FmlIn.proof_subst_ofRen Q ρ

theorem FmlIn.subst_subst {Γ Δ Θ : Ctx S} (Q : FmlIn T Γ) (σ : Subst Γ Δ) (τ : Subst Δ Θ) :
    (Q.subst σ).subst τ = Q.subst (σ.comp τ) :=
  FmlIn.proof_subst_subst Q σ τ

namespace CTm

/-- A renaming is a substitution. -/
theorem subst_ofRen {Γ Δ : Ctx S} {l : S.LTy} {P : S.CTy} (t : CTm T Γ l P) (ρ : Ren Γ Δ) :
    t.subst (Subst.ofRen ρ) = t.ren ρ :=
  proof_subst_ofRen t ρ

/-- Substitutions compose. -/
theorem subst_subst {Γ Δ Θ : Ctx S} {l : S.LTy} {P : S.CTy} (t : CTm T Γ l P) (σ : Subst Γ Δ)
    (τ : Subst Δ Θ) : (t.subst σ).subst τ = t.subst (σ.comp τ) :=
  proof_subst_subst t σ τ

/-- Weakening as a substitution. -/
theorem wk_eq_subst {Γ : Ctx S} {l : S.LTy} {P : S.CTy} {A : S.Ty} (t : CTm T Γ l P) :
    t.wk (A := A) = t.subst (Subst.ofRen Ren.wk) :=
  proof_wk_eq_subst t

/-- `t.wk[σ↑] = t[σ].wk` -/
theorem subst_wk {Γ Δ : Ctx S} {l : S.LTy} {P : S.CTy} {A : S.Ty} (t : CTm T Γ l P)
    (σ : Subst Γ Δ) : (t.wk (A := A)).subst σ.lift = (t.subst σ).wk :=
  proof_subst_wk t σ

/-- Substitution for the stoup commutes with a substitution of values. -/
theorem ssubst_subst {Γ Δ : Ctx S} {l₀ l : S.LTy} {P : S.CTy} (u : CTm T Γ l P)
    (θ : CTm T Γ l₀ (.lab l)) (σ : Subst Γ Δ) :
    (u.ssubst θ).subst σ = (u.subst σ).ssubst (θ.subst σ) := by
  induction u generalizing Δ l₀ <;> simp_all [CTm.ssubst, CTm.subst, subst_wk]

/-- Substitution for the stoup commutes with weakening. -/
theorem ssubst_wk {Γ : Ctx S} {l₀ l : S.LTy} {P : S.CTy} {A : S.Ty} (u : CTm T Γ l P)
    (θ : CTm T Γ l₀ (.lab l)) : (u.ssubst θ).wk (A := A) = u.wk.ssubst θ.wk := by
  rw [wk_eq_subst, wk_eq_subst, wk_eq_subst, ssubst_subst]

/-- Substitution commutes with a single substitution. -/
theorem subst_subst₁ {Γ Δ : Ctx S} {l : S.LTy} {P : S.CTy} {A : S.Ty} (r : CTm T (A :: Γ) l P)
    (v : Tm S .pure Γ A) (σ : Subst Γ Δ) :
    (r.subst₁ v).subst σ = (r.subst σ.lift).subst₁ (v.subst σ) := by
  simp only [CTm.subst₁, subst_subst, Subst.cons_comp, Subst.id_comp, Subst.lift_comp_cons,
    Subst.comp_id]

/-- Substitution commutes with a substitution for two variables. -/
theorem subst_subst₂ {Γ Δ : Ctx S} {l : S.LTy} {P : S.CTy} {A B : S.Ty}
    (r : CTm T (B :: A :: Γ) l P) (v : Tm S .pure Γ A) (w : Tm S .pure Γ B) (σ : Subst Γ Δ) :
    (r.subst₂ v w).subst σ = (r.subst σ.lift.lift).subst₂ (v.subst σ) (w.subst σ) := by
  simp only [CTm.subst₂, subst_subst, Subst.cons_comp, Subst.id_comp, Subst.lift_comp_cons,
    Subst.comp_id]

/-- Substitution commutes with `substTop`. -/
theorem subst_substTop {Γ Δ : Ctx S} {l : S.LTy} {P : S.CTy} {A A' : S.Ty}
    (r : CTm T (A' :: Γ) l P) (h : Tm S .pure (A :: Γ) A') (σ : Subst Γ Δ) :
    (r.substTop h).subst σ.lift = (r.subst σ.lift).substTop (h.subst σ.lift) :=
  proof_subst_substTop r h σ

/-- Substitution commutes with the substitution of a pair of variables for a variable. -/
theorem subst_pair {Γ Δ : Ctx S} {l : S.LTy} {P : S.CTy} {A B : S.Ty}
    (r : CTm T (.prod A B :: Γ) l P) (σ : Subst Γ Δ) :
    (r.subst Subst.pair).subst σ.lift.lift = (r.subst σ.lift).subst Subst.pair :=
  proof_subst_pair r σ

end CTm

end Ref

end SSA
