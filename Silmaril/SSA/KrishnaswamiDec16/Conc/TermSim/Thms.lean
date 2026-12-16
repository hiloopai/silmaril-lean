module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.TermSim.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Conc.TermSim

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/TermSim.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W}

variable {T : ThrModelD16 I}

namespace CTmD16.Sim

/-- `∼` is reflexive. -/
theorem refl : {Γ : Ctx S} → {l : S.LTy} → {P : S.CTy} → (r : CTmD16 T Γ l P) → Sim r r :=
  @proof_refl 𝔸 _ _ S W _ I T

/-- **Instances of related terms by substitutions with the same meaning are related.** -/
theorem subst {Γ : Ctx S} {l : S.LTy} {P : S.CTy} {r r' : CTmD16 T Γ l P} (h : Sim r r') :
    ∀ {Δ : Ctx S} {σ σ' : Subst Γ Δ}, I.substEnv σ = I.substEnv σ' →
      Sim (r.subst σ) (r'.subst σ') :=
  @proof_subst 𝔸 _ _ S W _ I T Γ l P r r' h

/-- Weakenings of related terms are related. -/
theorem wk {Γ : Ctx S} {l : S.LTy} {P : S.CTy} {r r' : CTmD16 T Γ l P} (h : Sim r r') (A : S.Ty) :
    Sim (r.wk (A := A)) r'.wk := by
  rw [CTmD16.wk_eq_subst, CTmD16.wk_eq_subst]
  exact h.subst rfl

/-- **`r[v/x] ∼ r[w/x]`** when `v` and `w` are equal in every environment. -/
theorem subst₁ {Γ : Ctx S} {l : S.LTy} {P : S.CTy} {A : S.Ty} (r : CTmD16 T (A :: Γ) l P)
    {v w : Tm S .pure Γ A} (h : ∀ γ, I.val v γ = I.val w γ) : Sim (r.subst₁ v) (r.subst₁ w) :=
  (refl r).subst (funext fun γ => by rw [I.substEnv_cons, I.substEnv_cons, h])

end CTmD16.Sim

end Ref

end SSA
