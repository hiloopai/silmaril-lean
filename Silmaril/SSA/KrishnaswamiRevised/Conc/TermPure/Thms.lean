module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.TermPure.Defs
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Conc.TermPure

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/TermPure.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I}

/-- A substitution goes inside the choice. -/
theorem CTm.choice_subst {Γ Δ : Ctx S} {l : S.LTy} (r r' : CTm T Γ l .reg) (σ : Subst Γ Δ) :
    (CTm.choice r r').subst σ = CTm.choice (r.subst σ) (r'.subst σ) :=
  CTm.proof_choice_subst r r' σ

/-- A renaming goes inside the choice. -/
theorem CTm.choice_ren {Γ Δ : Ctx S} {l : S.LTy} (r r' : CTm T Γ l .reg) (ρ : Ren Γ Δ) :
    (CTm.choice r r').ren ρ = CTm.choice (r.ren ρ) (r'.ren ρ) := by
  rw [← CTm.subst_ofRen, ← CTm.subst_ofRen, ← CTm.subst_ofRen, CTm.choice_subst]

/-- A substitution for the stoup goes inside the choice. -/
theorem CTm.choice_ssubst {Γ : Ctx S} {l₀ l : S.LTy} (r r' : CTm T Γ l .reg)
    (θ : CTm T Γ l₀ (.lab l)) :
    (CTm.choice r r').ssubst θ = CTm.choice (r.ssubst θ) (r'.ssubst θ) := by
  show CTm.inhale _ _ (.case _ (r.wk.wk.ssubst θ.wk.wk) (r'.wk.wk.ssubst θ.wk.wk)) = _
  rw [← CTm.ssubst_wk, ← CTm.ssubst_wk, ← CTm.ssubst_wk, ← CTm.ssubst_wk]
  rfl

namespace CTm.Pure

/-- A pure term is pure after a substitution. -/
theorem subst {Γ : Ctx S} {l : S.LTy} {P : S.CTy} {t : CTm T Γ l P} (h : t.Pure) :
    ∀ {Δ : Ctx S} (σ : Subst Γ Δ), (t.subst σ).Pure :=
  @proof_subst 𝔸 _ _ S W _ I T Γ l P t h

/-- A pure term is pure after a renaming. -/
theorem ren {Γ Δ : Ctx S} {l : S.LTy} {P : S.CTy} {t : CTm T Γ l P} (h : t.Pure) (ρ : Ren Γ Δ) :
    (t.ren ρ).Pure :=
  proof_ren h ρ

/-- A pure term is pure after a weakening. -/
theorem wk {Γ : Ctx S} {l : S.LTy} {P : S.CTy} {A : S.Ty} {t : CTm T Γ l P} (h : t.Pure) :
    (t.wk (A := A)).Pure :=
  proof_wk h

/-- A pure term with a pure term for its stoup is pure. -/
theorem ssubst {Γ : Ctx S} {l : S.LTy} {P : S.CTy} {u : CTm T Γ l P} (h : u.Pure) :
    ∀ {l₀ : S.LTy} {θ : CTm T Γ l₀ (.lab l)}, θ.Pure → (u.ssubst θ).Pure :=
  @proof_ssubst 𝔸 _ _ S W _ I T Γ l P u h

end CTm.Pure

/-- **The denotation of a pure term is a return.** -/
theorem CTm.Pure.isRet {Γ : Ctx S} {l : S.LTy} {P : S.CTy} {t : CTm T Γ l P} (h : t.Pure) :
    ∀ γ : I.env Γ, CSem.IsRet (t.den γ) :=
  CTm.Pure.proof_isRet h

/-- **The map of the exits of a pure label term.**  It has the support of the environment. -/
theorem CTm.Pure.exists_map {Γ : Ctx S} {l k : S.LTy} {h : CTm T Γ l (.lab k)} (hp : h.Pure)
    (γ : I.env Γ) : ∃ τ : I.lab k → I.lab l, (∀ e, h.den γ e = Tree.ret (τ e)) ∧
      FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) τ :=
  CTm.Pure.proof_exists_map hp γ

end Ref

end SSA
