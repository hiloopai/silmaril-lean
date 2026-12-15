module

public import Silmaril.SSA.Krishnaswami.Iter.Eqv.Thms
public import Silmaril.SSA.Krishnaswami.Iter.SubstLemmas.Thms
public import Silmaril.SSA.Krishnaswami.Lab.Eqv.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Iter/Derived.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# λ_iter: syntactic metatheory of the equational theory, and derived rules (proofs.md §0.4, §2.1)

* `Eqv.ren`, `Eqv.subst`: the theory is closed under renaming and under simultaneous pure
  substitution (the "standard facts" of proofs.md §0.4 for λ_iter).  Both are inductions on the
  derivation; the commutation identities they need are in `SSA/Iter/SubstLemmas.lean`.
* Substituting provably equal pure terms: `Eqv.subst₁_congr` is proofs.md 2.1(a),
  `Eqv.substTop_congr` is its `substTop` form, and `Eqv.subst_congr` is the general statement
  for pointwise provably equal substitutions (`SubstEqv`).
* `Eqv.letpair_eta_pure` (2.1(c)), `Eqv.case_eta_pure` (2.1(d)), `Eqv.zero_eta_self` and
  `Eqv.zero_eta_pure` (2.1(e)), `Eqv.let_abort` (2.1(f)).
* `Eqv.of_VEqv` (2.1(g), which is also 6.5(i)): every value equation of λ_lab is derivable in
  λ_iter.
* Corollaries in the forms used by proofs.md §6.4, §6.5 and §6.7: let-β in several shapes,
  β-rules with a pure scrutinee, the η-rules at a variable, one-sided congruences, the binding
  rules under a `let`, iter-β and uniformity for a loop started at a variable, and `Trans` and
  `Setoid` structure for `calc` proofs and quotients.

2.1(b) is the list of binding rules `Eqv.pop_bind`, `Eqv.eop_bind`, `Eqv.inl_bind`,
`Eqv.inr_bind`, `Eqv.letpair_bind`, `Eqv.case_bind`, `Eqv.abort_bind`, `Eqv.iter_bind` and
`Eqv.pair_bind`, which are rules of the theory (`SSA/Iter/Eqv.lean`); nothing is proved for it
here.

A pure term `v : Tm S .pure Γ A` takes part in an equation through `v.up : Tm S .imp Γ A`.
-/

@[expose] public section

namespace SSA

variable {S : Sig}

open Tm

namespace Eqv

/-! ## `Eqv` as an equivalence relation -/

attribute [refl] Eqv.refl

attribute [symm] Eqv.symm

/-- `Eqv.refl` with the term implicit. -/
theorem rfl {Γ : Ctx S} {A : S.Ty} {a : Tm S .imp Γ A} : Eqv a a := .refl a

/-- Identical terms are provably equal. -/
theorem of_eq {Γ : Ctx S} {A : S.Ty} {a a' : Tm S .imp Γ A} (h : a = a') : Eqv a a' :=
  h ▸ .refl a

theorem equivalence {Γ : Ctx S} {A : S.Ty} :
    Equivalence (Eqv : Tm S .imp Γ A → Tm S .imp Γ A → Prop) :=
  ⟨Eqv.refl, Eqv.symm, Eqv.trans⟩

/-- Provable equality as a setoid on the terms of one context and type.

This is a definition and not an instance: as an instance it would make the notation `a ≈ a'`
ambiguous between `Eqv` and `HasEquiv.Equiv`. -/
@[reducible]
def setoid (S : Sig) (Γ : Ctx S) (A : S.Ty) : Setoid (Tm S .imp Γ A) :=
  ⟨Eqv, equivalence⟩

instance {Γ : Ctx S} {A : S.Ty} :
    Trans (Eqv : Tm S .imp Γ A → Tm S .imp Γ A → Prop) Eqv Eqv :=
  ⟨Eqv.trans⟩

/-- Rewrite the left side by an identity of terms. -/
theorem trans_eq {Γ : Ctx S} {A : S.Ty} {a a' a'' : Tm S .imp Γ A} (h : Eqv a a')
    (e : a' = a'') : Eqv a a'' :=
  e ▸ h

/-- Rewrite the right side by an identity of terms. -/
theorem eq_trans {Γ : Ctx S} {A : S.Ty} {a a' a'' : Tm S .imp Γ A} (e : a = a')
    (h : Eqv a' a'') : Eqv a a'' :=
  e ▸ h

end Eqv

/-- Two pure substitutions are pointwise provably equal. -/
def SubstEqv {Γ Δ : Ctx S} (σ σ' : Subst Γ Δ) : Prop :=
  ∀ ⦃A : S.Ty⦄ (x : Var Γ A), Eqv ((σ x).up : Tm S .imp Δ A) (σ' x).up

end SSA
