module

public import Silmaril.SSA.Krishnaswami9BA.Conc.Marks.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Ref.Subst.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/Marks.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

variable {S : Sig} {𝒟 : S.BaseDes}

/-! ## Environments -/

namespace Ref

open Nom

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type} [NomSepAlg 𝔸 W]

namespace Interpretation

variable (I : Interpretation 𝔸 𝒟 W) {Γ Δ : Ctx S} {A : S.Ty}

/-- The computational part of an environment. -/
noncomputable def cenv (c : Comp Γ) (γ : I.env Γ) : I.env c.ctx := I.renEnv c.incl γ

/-- **The value of `v.lg`** is the value of `v` at the computational part of the environment. -/
theorem val_lg {c : Comp Γ} (v : Tm S .pure c.ctx A) (γ : I.env Γ) :
    I.val v.lg γ = I.val v (I.cenv c γ) :=
  I.val_ren v c.incl γ

theorem var_cenv (c : Comp Γ) (γ : I.env Γ) (x : Var c.ctx A) :
    I.var x (I.cenv c γ) = I.var (c.incl x) γ :=
  I.var_renEnv c.incl γ x

theorem cenv_smul (c : Comp Γ) (π : FinPerm 𝔸) (γ : I.env Γ) :
    I.cenv c (π • γ) = π • I.cenv c γ :=
  I.renEnv_smul c.incl π γ

/-- A computational variable is in the computational part. -/
theorem cenv_c (c : Comp Γ) (γ : I.env Γ) (a : I.ty A) :
    I.cenv (c.c (A := A)) ((γ, a) : I.env (A :: Γ)) = (I.cenv c γ, a) :=
  I.renEnv_lift c.incl γ a

end Interpretation

end Ref

end SSA.Designated
