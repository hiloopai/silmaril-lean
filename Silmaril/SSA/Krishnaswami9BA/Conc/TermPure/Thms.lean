module

public import Silmaril.SSA.Krishnaswami9BA.Conc.TermPure.Defs
import Silmaril.Proofs.SSA.Krishnaswami9BA.Conc.TermPure

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/TermPure.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I}

/-- A substitution goes inside the choice. -/
theorem CTm9BA.choice_subst {Γ Δ : Ctx S} {ξ : Comp Γ} {l : S.LTy} (r r' : CTm9BA T Γ ξ l .reg)
    {ζ : Comp Δ} (σ : MSubst ξ ζ) :
    (CTm9BA.choice r r').subst σ = CTm9BA.choice (r.subst σ) (r'.subst σ) :=
  CTm9BA.proof_choice_subst r r' σ

/-- A renaming goes inside the choice. -/
theorem CTm9BA.choice_ren {Γ Δ : Ctx S} {ξ : Comp Γ} {l : S.LTy} (r r' : CTm9BA T Γ ξ l .reg) {ζ : Comp Δ}
    (ρ : MRen ξ ζ) :
    (CTm9BA.choice r r').ren ρ = CTm9BA.choice (r.ren ρ) (r'.ren ρ) := by
  rw [← CTm9BA.subst_ofRen, ← CTm9BA.subst_ofRen, ← CTm9BA.subst_ofRen, CTm9BA.choice_subst]

/-- A substitution for the stoup goes inside the choice. -/
theorem CTm9BA.choice_ssubst {Γ : Ctx S} {ξ : Comp Γ} {l₀ l : S.LTy} (r r' : CTm9BA T Γ ξ l .reg)
    (θ : CTm9BA T Γ ξ l₀ (.lab l)) :
    (CTm9BA.choice r r').ssubst θ = CTm9BA.choice (r.ssubst θ) (r'.ssubst θ) := by
  show CTm9BA.op _ _ (.case _ (r.wk.wk.ssubst θ.wk.wk) (r'.wk.wk.ssubst θ.wk.wk)) = _
  rw [← CTm9BA.ssubst_wk, ← CTm9BA.ssubst_wk, ← CTm9BA.ssubst_wk, ← CTm9BA.ssubst_wk]
  rfl

namespace CTm9BA.Pure

/-- A pure term is pure after a substitution. -/
theorem subst {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {P : S.CTy} {t : CTm9BA T Γ ξ l P} (h : t.Pure) :
    ∀ {Δ : Ctx S} {ζ : Comp Δ} (σ : MSubst ξ ζ), (t.subst σ).Pure :=
  @proof_subst 𝔸 _ _ S W _ I T Γ ξ l P t h

/-- A pure term is pure after a renaming. -/
theorem ren {Γ Δ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {P : S.CTy} {t : CTm9BA T Γ ξ l P} (h : t.Pure)
    {ζ : Comp Δ} (ρ : MRen ξ ζ) :
    (t.ren ρ).Pure :=
  proof_ren h ρ

/-- A pure term is pure after a weakening. -/
theorem wk {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {P : S.CTy} {A : S.Ty} {t : CTm9BA T Γ ξ l P}
    (h : t.Pure) :
    (t.wk (A := A)).Pure :=
  proof_wk h

/-- A pure term with a pure term for its stoup is pure. -/
theorem ssubst {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {P : S.CTy} {u : CTm9BA T Γ ξ l P} (h : u.Pure) :
    ∀ {l₀ : S.LTy} {θ : CTm9BA T Γ ξ l₀ (.lab l)}, θ.Pure → (u.ssubst θ).Pure :=
  @proof_ssubst 𝔸 _ _ S W _ I T Γ ξ l P u h

end CTm9BA.Pure

/-- **The denotation of a pure term is a return.** -/
theorem CTm9BA.Pure.isRet {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {P : S.CTy} {t : CTm9BA T Γ ξ l P}
    (h : t.Pure) :
    ∀ γ : I.env Γ, CSemD16.IsRet (t.den γ) :=
  CTm9BA.Pure.proof_isRet h

/-- **The map of the exits of a pure label term.**  It has the support of the environment. -/
theorem CTm9BA.Pure.exists_map {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {h : CTm9BA T Γ ξ l (.lab k)}
    (hp : h.Pure)
    (γ : I.env Γ) : ∃ τ : I.lab k → I.lab l, (∀ e, h.den γ e = Tree.ret (τ e)) ∧
      FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) τ :=
  CTm9BA.Pure.proof_exists_map hp γ

end Ref

end SSA
