module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.TermPure.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Conc.TermPure

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/TermPure.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I}

/-- A substitution goes inside the choice. -/
theorem CTmD16.choice_subst {Γ Δ : Ctx S} {l : S.LTy} (r r' : CTmD16 T Γ l .reg) (σ : Subst Γ Δ) :
    (CTmD16.choice r r').subst σ = CTmD16.choice (r.subst σ) (r'.subst σ) :=
  CTmD16.proof_choice_subst r r' σ

/-- A renaming goes inside the choice. -/
theorem CTmD16.choice_ren {Γ Δ : Ctx S} {l : S.LTy} (r r' : CTmD16 T Γ l .reg) (ρ : Ren Γ Δ) :
    (CTmD16.choice r r').ren ρ = CTmD16.choice (r.ren ρ) (r'.ren ρ) := by
  rw [← CTmD16.subst_ofRen, ← CTmD16.subst_ofRen, ← CTmD16.subst_ofRen, CTmD16.choice_subst]

/-- A substitution for the stoup goes inside the choice. -/
theorem CTmD16.choice_ssubst {Γ : Ctx S} {l₀ l : S.LTy} (r r' : CTmD16 T Γ l .reg)
    (θ : CTmD16 T Γ l₀ (.lab l)) :
    (CTmD16.choice r r').ssubst θ = CTmD16.choice (r.ssubst θ) (r'.ssubst θ) := by
  show CTmD16.op _ _ (.case _ (r.wk.wk.ssubst θ.wk.wk) (r'.wk.wk.ssubst θ.wk.wk)) = _
  rw [← CTmD16.ssubst_wk, ← CTmD16.ssubst_wk, ← CTmD16.ssubst_wk, ← CTmD16.ssubst_wk]
  rfl

namespace CTmD16.Pure

/-- A pure term is pure after a substitution. -/
theorem subst {Γ : Ctx S} {l : S.LTy} {P : S.CTy} {t : CTmD16 T Γ l P} (h : t.Pure) :
    ∀ {Δ : Ctx S} (σ : Subst Γ Δ), (t.subst σ).Pure :=
  @proof_subst 𝔸 _ _ S W _ I T Γ l P t h

/-- A pure term is pure after a renaming. -/
theorem ren {Γ Δ : Ctx S} {l : S.LTy} {P : S.CTy} {t : CTmD16 T Γ l P} (h : t.Pure) (ρ : Ren Γ Δ) :
    (t.ren ρ).Pure :=
  proof_ren h ρ

/-- A pure term is pure after a weakening. -/
theorem wk {Γ : Ctx S} {l : S.LTy} {P : S.CTy} {A : S.Ty} {t : CTmD16 T Γ l P} (h : t.Pure) :
    (t.wk (A := A)).Pure :=
  proof_wk h

/-- A pure term with a pure term for its stoup is pure. -/
theorem ssubst {Γ : Ctx S} {l : S.LTy} {P : S.CTy} {u : CTmD16 T Γ l P} (h : u.Pure) :
    ∀ {l₀ : S.LTy} {θ : CTmD16 T Γ l₀ (.lab l)}, θ.Pure → (u.ssubst θ).Pure :=
  @proof_ssubst 𝔸 _ _ S W _ I T Γ l P u h

end CTmD16.Pure

/-- **The denotation of a pure term is a return.** -/
theorem CTmD16.Pure.isRet {Γ : Ctx S} {l : S.LTy} {P : S.CTy} {t : CTmD16 T Γ l P} (h : t.Pure) :
    ∀ γ : I.env Γ, CSemD16.IsRet (t.den γ) :=
  CTmD16.Pure.proof_isRet h

/-- **The map of the exits of a pure label term.**  It has the support of the environment. -/
theorem CTmD16.Pure.exists_map {Γ : Ctx S} {l k : S.LTy} {h : CTmD16 T Γ l (.lab k)} (hp : h.Pure)
    (γ : I.env Γ) : ∃ τ : I.lab k → I.lab l, (∀ e, h.den γ e = Tree.ret (τ e)) ∧
      FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) τ :=
  CTmD16.Pure.proof_exists_map hp γ

end Ref

end SSA
