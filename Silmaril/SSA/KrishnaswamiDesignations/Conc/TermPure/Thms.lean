module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.TermPure.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Conc.TermPure

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/TermPure.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩}

/-- A substitution goes inside the choice. -/
theorem CTm.choice_subst {Γ Δ : Ctx S} {ξ : Comp Γ} {l : S.LTy} (r r' : CTm T Γ ξ l .reg)
    {ζ : Comp Δ} (σ : MSubst ξ ζ) :
    (CTm.choice r r').subst σ = CTm.choice (r.subst σ) (r'.subst σ) :=
  CTm.proof_choice_subst r r' σ

/-- A renaming goes inside the choice. -/
theorem CTm.choice_ren {Γ Δ : Ctx S} {ξ : Comp Γ} {l : S.LTy} (r r' : CTm T Γ ξ l .reg) {ζ : Comp Δ}
    (ρ : MRen ξ ζ) :
    (CTm.choice r r').ren ρ = CTm.choice (r.ren ρ) (r'.ren ρ) := by
  rw [← CTm.subst_ofRen, ← CTm.subst_ofRen, ← CTm.subst_ofRen, CTm.choice_subst]

/-- A substitution for the stoup goes inside the choice. -/
theorem CTm.choice_ssubst {Γ : Ctx S} {ξ : Comp Γ} {l₀ l : S.LTy} (r r' : CTm T Γ ξ l .reg)
    (θ : CTm T Γ ξ l₀ (.lab l)) :
    (CTm.choice r r').ssubst θ = CTm.choice (r.ssubst θ) (r'.ssubst θ) := by
  show CTm.op _ _ (.case _ (r.wk.wk.ssubst θ.wk.wk) (r'.wk.wk.ssubst θ.wk.wk)) = _
  rw [← CTm.ssubst_wk, ← CTm.ssubst_wk, ← CTm.ssubst_wk, ← CTm.ssubst_wk]
  rfl

namespace CTm.Pure

/-- A pure term is pure after a substitution. -/
theorem subst {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {P : S.CTy} {t : CTm T Γ ξ l P} (h : t.Pure) :
    ∀ {Δ : Ctx S} {ζ : Comp Δ} (σ : MSubst ξ ζ), (t.subst σ).Pure :=
  @proof_subst 𝔸 _ _ S 𝒟 𝒩 W _ I T Γ ξ l P t h

/-- A pure term is pure after a renaming. -/
theorem ren {Γ Δ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {P : S.CTy} {t : CTm T Γ ξ l P} (h : t.Pure)
    {ζ : Comp Δ} (ρ : MRen ξ ζ) :
    (t.ren ρ).Pure :=
  proof_ren h ρ

/-- A pure term is pure after a weakening. -/
theorem wk {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {P : S.CTy} {A : S.Ty} {t : CTm T Γ ξ l P}
    (h : t.Pure) :
    (t.wk (A := A)).Pure :=
  proof_wk h

/-- A pure term with a pure term for its stoup is pure. -/
theorem ssubst {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {P : S.CTy} {u : CTm T Γ ξ l P} (h : u.Pure) :
    ∀ {l₀ : S.LTy} {θ : CTm T Γ ξ l₀ (.lab l)}, θ.Pure → (u.ssubst θ).Pure :=
  @proof_ssubst 𝔸 _ _ S 𝒟 𝒩 W _ I T Γ ξ l P u h

end CTm.Pure

/-- **The denotation of a pure term is a return.** -/
theorem CTm.Pure.isRet {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {P : S.CTy} {t : CTm T Γ ξ l P}
    (h : t.Pure) :
    ∀ γ : I.env Γ, CSem.IsRet (t.den γ) :=
  CTm.Pure.proof_isRet h

/-- **The map of the exits of a pure label term.**  It has the support of the environment. -/
theorem CTm.Pure.exists_map {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {h : CTm T Γ ξ l (.lab k)}
    (hp : h.Pure)
    (γ : I.env Γ) : ∃ τ : I.lab k → I.lab l, (∀ e, h.den γ e = Tree.ret (τ e)) ∧
      FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) τ :=
  CTm.Pure.proof_exists_map hp γ

end Ref

end SSA.Designated
