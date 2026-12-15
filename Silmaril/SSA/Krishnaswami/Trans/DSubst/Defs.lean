module

public import Silmaril.SSA.Krishnaswami.Trans.Defs.Thms
public import Silmaril.SSA.Krishnaswami.Lab.SubstLemmas.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Trans/DSubst.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# `D` commutes with renaming and substitution of values, and preserves purity (proofs.md §4.3)

The translation `D` (`LTm.D`, `SSA/Trans/Defs.lean`) sends a region over `Γ` to a λ_iter term
over `Γ`, and a label term of type `M` over `Γ` to a λ_iter term over `Γ, y : |M|`
(`CTy.ext`).  A renaming or substitution of the value variables of `Γ` therefore acts on the
translation of a label term *under one binder*: `CTy.extRen` and `CTy.extSubst` give the
renaming and the substitution of the translated context.

* `LTm.D_ren`, `LTm.D_subst`: `D⟦u[ρ]⟧ ≡ D⟦u⟧[ρ]` and `D⟦u[σ]⟧ ≡ D⟦u⟧[σ]`, for label terms and
  regions at once.  The second is the last statement of proofs.md 4.3.
* The instances for regions (`LTm.D_ren_reg`, `LTm.D_wk`, `LTm.D_wk₁`, `LTm.D_subst_reg`,
  `LTm.D_subst₁`, `LTm.D_subst₂`, `LTm.D_subst_pair`, `LTm.D_substTop`) and for label terms
  (`LTm.D_ren_lbl`, `LTm.D_wk_lbl`, `LTm.D_wk_wk_lbl`, `LTm.D_subst_lbl`, `LTm.D_subst₁_lbl`).
* `LTm.Pure.D`: the translation of a pure label term or region is the subsumption `w.up` of a
  pure λ_iter term `w` (proofs.md 4.3, "if `t` or `r` is pure then so is its translation").

That `D` preserves typing (4.3(i), (ii)) is the type of `LTm.D`: the syntax is intrinsically
typed.
-/

@[expose] public section

namespace SSA

variable {S : Sig}

/-- The action of a renaming of `Γ` on the context of a translation: under the extra variable
for a label term, the renaming itself for a region. -/
@[reducible]
def CTy.extRen {Γ Δ : Ctx S} : (P : S.CTy) → Ren Γ Δ → Ren (P.ext Γ) (P.ext Δ)
  | .lab _, ρ => ρ.lift
  | .reg, ρ => ρ

/-- The action of a substitution for the variables of `Γ` on the context of a translation:
under the extra variable for a label term, the substitution itself for a region. -/
@[reducible]
def CTy.extSubst {Γ Δ : Ctx S} : (P : S.CTy) → Subst Γ Δ → Subst (P.ext Γ) (P.ext Δ)
  | .lab _, σ => σ.lift
  | .reg, σ => σ

end SSA
