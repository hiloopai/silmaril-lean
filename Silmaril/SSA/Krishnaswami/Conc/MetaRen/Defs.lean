module

public import Silmaril.SSA.Krishnaswami.Conc.MetaSubst.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaRen.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# (S2) Weakening, and renaming (notes/concurrent/theorems.md 6.1, proofs-syntax.md)

A derivable judgement is derivable after a renaming of its value variables, so after adding
variables to its context.

A renaming is a substitution (`CTm.subst_ofRen`, `Assn.substS_ofRen`, `LTyR.substS_ofRen`), so this
is (S3) at a substitution of variables.  The effect of the renamed judgement is
`𝓔.ren ρ ε = 𝓔.subst (Subst.ofRen ρ) ε`.  For weakening by one variable the effect is `𝓔.wk ε`, by
the law `CEffAlg.wk_eq`.

* `LTyR.ren`: renaming of a label type.  `LTyR.substS_ofRen`.
* `Assn.wk_eq_ren`, `LTyR.wk_eq_ren`: weakening is the renaming `Ren.wk`.
* `CJudg.ren`, `CJudg.wk`; `CJudg.subst_ofRen`, `CJudg.wk_eq_ren`.
* `CDerOn.ren`: **(S2)**, for a renaming and a set of rules, with the hypotheses of (S3): the set
  has `conseq`; where it has the rule `law`, the laws are closed under substitution
  (`CLaw.SubstClosed`).  `CDerOn.wk`: weakening by one variable.
* `CDerOn.ren_typing`, `CDerOn.wk_typing`: for a typing and a set of rules without `eq-effect`,
  with no hypothesis on the laws.
* `CDerOn.ren_reg`, `CDerOn.ren_lab`, `CDerOn.wk_reg`, `CDerOn.wk_lab`, `CDerOn.wk_eqReg`,
  `CDerOn.wk_eqLab`: the same for each form of judgement, in the form in which the rules with a
  binder have their premises.
* `CDer.ren`, `CDer.wk`, `CDer.wk_reg`, `CDer.wk_lab`, `CDer.wk_eqReg`, `CDer.wk_eqLab`: **(S2)**
  for the whole calculus, typing and equations.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ Δ : Ctx S}

/-- Renaming of a label type. -/
def LTyR.ren {l : S.LTy} (L : LTyR I Γ l) (ρ : Ren Γ Δ) : LTyR I Δ l :=
  L.map (I.renEnv ρ) (I.renEnv_smul ρ)

variable {T : ThrModel I} {𝓔 : CEffAlg T} {Sg : Specs I} {Ax : CAx T}

/-- `J[ρ]`: the renaming in the stoup type, the terms, the type and the effect. -/
noncomputable def CJudg.ren : (j : CJudg T 𝓔) → {Δ : Ctx S} → Ren j.ctx Δ →
    CJudg T 𝓔
  | .reg μ L r P ε, _, ρ => .reg μ (L.ren ρ) (r.ren ρ) (P.ren ρ) (𝓔.ren ρ ε)
  | .lab μ L t M, _, ρ => .lab μ (L.ren ρ) (t.ren ρ) (M.ren ρ)
  | .eqReg b L r r' P, _, ρ => .eqReg b (L.ren ρ) (r.ren ρ) (r'.ren ρ) (P.ren ρ)
  | .eqLab b L t t' M, _, ρ => .eqLab b (L.ren ρ) (t.ren ρ) (t'.ren ρ) (M.ren ρ)

/-- The judgement weakened by one variable. -/
noncomputable def CJudg.wk (A : S.Ty) : CJudg T 𝓔 → CJudg T 𝓔
  | .reg μ L r P ε => .reg μ (L.wk (A := A)) r.wk P.wk (𝓔.wk ε)
  | .lab μ L t M => .lab μ (L.wk (A := A)) t.wk M.wk
  | .eqReg b L r r' P => .eqReg b (L.wk (A := A)) r.wk r'.wk P.wk
  | .eqLab b L t t' M => .eqLab b (L.wk (A := A)) t.wk t'.wk M.wk

end Ref

end SSA
