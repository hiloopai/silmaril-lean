module

public import Silmaril.SSA.BaseStructure.Weakening.Defs

/-!
# Unrestricted substitution and weakening preserve semantic validity

New proof for Neel Krishnaswami's *ssa-v2*, `notes/lab-assertions-theory.md` §1.3.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/guides/ssa-base-structure.md`.
-/

@[expose] public section

namespace SSA.BaseStructure.Weakening.Proofs

open Nom Ref SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
    {I : Model 𝔸 S W} {𝓔 : EffAlg I} {Γ Δ : Ctx S} {l k : S.LTy}

private theorem valid_lab {L : LTyR I Γ l} {t : RTm I Γ l (.lab k)} {M : LTyR I Γ k} {m : Mode}
    (h : ValidLab m L t M) (σ : Subst Γ Δ) :
    ValidLab m (L.substS σ) (t.subst σ) (M.substS σ) := by
  intro δ a
  rw [RTm.den_subst, LTyR.fx_substS, LTyR.post_substS, LTyR.fx_substS,
    LTyR.substS, LTyR.at_map]
  exact (h _ a).monoD (Finset.union_subset_union (supp_substEnv σ δ) subset_rfl)

private theorem valid_eqLab {L : LTyR I Γ l} {t u : RTm I Γ l (.lab k)} {M : LTyR I Γ k}
    (h : EqLab L t u M) (σ : Subst Γ Δ) :
    EqLab (L.substS σ) (t.subst σ) (u.subst σ) (M.substS σ) := by
  unfold EqLab
  rw [← subst_set]
  refine ⟨valid_lab h.1 σ, valid_lab h.2.1 σ, ?_⟩
  intro δ a
  rw [RTm.den_subst, RTm.den_subst, LTyR.substS, LTyR.at_map]
  exact h.2.2 _ a

/-- Semantic substitution for all four judgments, with no equality of supports. -/
theorem valid_subst (g : EffectSubst 𝓔) {j : Judg I 𝓔} (h : j.Valid) (σ : Subst (ctx j) Δ) :
    (subst g j σ).Valid := by
  cases j <;> simp only [ctx] at σ
  case reg =>
    simp only [subst, Judg.Valid]
    erw [g.fx]
    exact ValidReg.substS h σ
  case lab => exact valid_lab h σ
  case eqReg => exact EqReg.substS h σ
  case eqLab => exact valid_eqLab h σ

/-- Semantic weakening also allows variables that carry names. -/
theorem valid_wk (g : EffectSubst 𝓔) {j : Judg I 𝓔} (h : j.Valid) (A : S.Ty) :
    (wk A j).Valid := by
  have ih := valid_subst g h (Subst.ofRen (Ren.wk (A := A)))
  cases j <;> simpa only [wk, subst, ctx, LTyR.substS_ofRen, ← LTyR.wk_eq_ren,
    Assn.substS_ofRen, ← Assn.wk_eq_ren, ← wk_eq_subst, g.of_wk] using ih

end SSA.BaseStructure.Weakening.Proofs
