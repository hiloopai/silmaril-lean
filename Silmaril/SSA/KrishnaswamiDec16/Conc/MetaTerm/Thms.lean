module

public import Silmaril.SSA.Krishnaswami.Conc.MetaTerm.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.Subst.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Conc.MetaTerm

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaTerm.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W}

namespace ModelD16

variable (I)

/-- The map of environments of a renaming, read as a substitution. -/
theorem substEnv_ofRen {Γ Δ : Ctx S} (ρ : Ren Γ Δ) (δ : I.env Δ) :
    I.substEnv (Subst.ofRen ρ) δ = I.renEnv ρ δ :=
  proof_substEnv_ofRen I ρ δ

/-- The map of environments of a composite. -/
theorem substEnv_comp {Γ Δ Θ : Ctx S} (σ : Subst Γ Δ) (τ : Subst Δ Θ) (θ : I.env Θ) :
    I.substEnv (σ.comp τ) θ = I.substEnv σ (I.substEnv τ θ) :=
  proof_substEnv_comp I σ τ θ

end ModelD16

theorem AssnD16.substS_ofRen {Γ Δ : Ctx S} (P : AssnD16 I Γ) (ρ : Ren Γ Δ) :
    P.substS (Subst.ofRen ρ) = P.ren ρ :=
  AssnD16.proof_substS_ofRen P ρ

theorem AssnD16.substS_substS {Γ Δ Θ : Ctx S} (P : AssnD16 I Γ) (σ : Subst Γ Δ) (τ : Subst Δ Θ) :
    (P.substS σ).substS τ = P.substS (σ.comp τ) :=
  AssnD16.proof_substS_substS P σ τ

variable {T : ThrModelD16 I}

/-- Formulas over a context are equal when they are the same closed formula at each
environment, and have the same level. -/
theorem FmlInD16.ext' {Γ : Ctx S} {Q Q' : FmlInD16 T Γ} (h : ∀ γ, Q.at γ = Q'.at γ)
    (hl : Q.lv = Q'.lv) : Q = Q' :=
  FmlInD16.proof_ext' h hl

theorem FmlInD16.subst_ofRen {Γ Δ : Ctx S} (Q : FmlInD16 T Γ) (ρ : Ren Γ Δ) :
    Q.subst (Subst.ofRen ρ) = Q.ren ρ :=
  FmlInD16.proof_subst_ofRen Q ρ

theorem FmlInD16.subst_subst {Γ Δ Θ : Ctx S} (Q : FmlInD16 T Γ) (σ : Subst Γ Δ) (τ : Subst Δ Θ) :
    (Q.subst σ).subst τ = Q.subst (σ.comp τ) :=
  FmlInD16.proof_subst_subst Q σ τ

namespace CTmD16

/-- A renaming is a substitution. -/
theorem subst_ofRen {Γ Δ : Ctx S} {l : S.LTy} {P : S.CTy} (t : CTmD16 T Γ l P) (ρ : Ren Γ Δ) :
    t.subst (Subst.ofRen ρ) = t.ren ρ :=
  proof_subst_ofRen t ρ

/-- Substitutions compose. -/
theorem subst_subst {Γ Δ Θ : Ctx S} {l : S.LTy} {P : S.CTy} (t : CTmD16 T Γ l P) (σ : Subst Γ Δ)
    (τ : Subst Δ Θ) : (t.subst σ).subst τ = t.subst (σ.comp τ) :=
  proof_subst_subst t σ τ

/-- Weakening as a substitution. -/
theorem wk_eq_subst {Γ : Ctx S} {l : S.LTy} {P : S.CTy} {A : S.Ty} (t : CTmD16 T Γ l P) :
    t.wk (A := A) = t.subst (Subst.ofRen Ren.wk) :=
  proof_wk_eq_subst t

/-- `t.wk[σ↑] = t[σ].wk` -/
theorem subst_wk {Γ Δ : Ctx S} {l : S.LTy} {P : S.CTy} {A : S.Ty} (t : CTmD16 T Γ l P)
    (σ : Subst Γ Δ) : (t.wk (A := A)).subst σ.lift = (t.subst σ).wk :=
  proof_subst_wk t σ

/-- Substitution for the stoup commutes with a substitution of values. -/
theorem ssubst_subst {Γ Δ : Ctx S} {l₀ l : S.LTy} {P : S.CTy} (u : CTmD16 T Γ l P)
    (θ : CTmD16 T Γ l₀ (.lab l)) (σ : Subst Γ Δ) :
    (u.ssubst θ).subst σ = (u.subst σ).ssubst (θ.subst σ) := by
  induction u generalizing Δ l₀ <;> simp_all [CTmD16.ssubst, CTmD16.subst, subst_wk]

/-- Substitution for the stoup commutes with weakening. -/
theorem ssubst_wk {Γ : Ctx S} {l₀ l : S.LTy} {P : S.CTy} {A : S.Ty} (u : CTmD16 T Γ l P)
    (θ : CTmD16 T Γ l₀ (.lab l)) : (u.ssubst θ).wk (A := A) = u.wk.ssubst θ.wk := by
  rw [wk_eq_subst, wk_eq_subst, wk_eq_subst, ssubst_subst]

/-- Substitution commutes with a single substitution. -/
theorem subst_subst₁ {Γ Δ : Ctx S} {l : S.LTy} {P : S.CTy} {A : S.Ty} (r : CTmD16 T (A :: Γ) l P)
    (v : Tm S .pure Γ A) (σ : Subst Γ Δ) :
    (r.subst₁ v).subst σ = (r.subst σ.lift).subst₁ (v.subst σ) := by
  simp only [CTmD16.subst₁, subst_subst, Subst.cons_comp, Subst.id_comp, Subst.lift_comp_cons,
    Subst.comp_id]

/-- Substitution commutes with a substitution for two variables. -/
theorem subst_subst₂ {Γ Δ : Ctx S} {l : S.LTy} {P : S.CTy} {A B : S.Ty}
    (r : CTmD16 T (B :: A :: Γ) l P) (v : Tm S .pure Γ A) (w : Tm S .pure Γ B) (σ : Subst Γ Δ) :
    (r.subst₂ v w).subst σ = (r.subst σ.lift.lift).subst₂ (v.subst σ) (w.subst σ) := by
  simp only [CTmD16.subst₂, subst_subst, Subst.cons_comp, Subst.id_comp, Subst.lift_comp_cons,
    Subst.comp_id]

/-- Substitution commutes with `substTop`. -/
theorem subst_substTop {Γ Δ : Ctx S} {l : S.LTy} {P : S.CTy} {A A' : S.Ty}
    (r : CTmD16 T (A' :: Γ) l P) (h : Tm S .pure (A :: Γ) A') (σ : Subst Γ Δ) :
    (r.substTop h).subst σ.lift = (r.subst σ.lift).substTop (h.subst σ.lift) :=
  proof_subst_substTop r h σ

/-- Substitution commutes with the substitution of a pair of variables for a variable. -/
theorem subst_pair {Γ Δ : Ctx S} {l : S.LTy} {P : S.CTy} {A B : S.Ty}
    (r : CTmD16 T (.prod A B :: Γ) l P) (σ : Subst Γ Δ) :
    (r.subst Subst.pair).subst σ.lift.lift = (r.subst σ.lift).subst Subst.pair :=
  proof_subst_pair r σ

end CTmD16

end Ref

end SSA
