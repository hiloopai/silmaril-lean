module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Marks.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Conc.Marks

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/Marks.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

variable {S : Sig} {𝒟 : S.BaseDes}

namespace Ref

open Nom

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type} [NomSepAlg 𝔸 W]

namespace Interpretation

variable (I : Interpretation 𝔸 𝒟 W) {Γ Δ : Ctx S} {A : S.Ty}

/-- A ghost variable is not. -/
theorem cenv_g (c : Comp Γ) (γ : I.env Γ) (a : I.ty A) :
    I.cenv (c.g (A := A)) ((γ, a) : I.env (A :: Γ)) = I.cenv c γ :=
  proof_cenv_g I c γ a

/-- The newest variable, computational, at an environment. -/
theorem val_lg_z (c : Comp Γ) (γ : I.env Γ) (a : I.ty A) :
    I.val (Tm.lg (c := c.c (A := A)) (.var .z)) ((γ, a) : I.env (A :: Γ)) = a := by
  simp only [Tm.lg, Tm.ren, Interpretation.val]
  rfl

/-- A value under one more computational variable, at an environment. -/
theorem val_lg_wk {B : S.Ty} {c : Comp Γ} (v : Tm S .pure c.ctx A) (γ : I.env Γ) (b : I.ty B) :
    I.val (Tm.lg (c := c.c (A := B)) v.wk) ((γ, b) : I.env (B :: Γ)) = I.val v.lg γ := by
  rw [Tm.lg_wkC, I.val_ren, I.renEnv_wk]

/-- A value under one more ghost variable, at an environment. -/
theorem val_lg_wkG {B : S.Ty} {c : Comp Γ} (v : Tm S .pure c.ctx A) (γ : I.env Γ) (b : I.ty B) :
    I.val (Tm.lg (c := c.g (A := B)) v) ((γ, b) : I.env (B :: Γ)) = I.val v.lg γ := by
  rw [Tm.lg_wkG, I.val_ren, I.renEnv_wk]

/-- The computational part of a renamed environment. -/
theorem cenv_renEnv {c : Comp Γ} {d : Comp Δ} (ρ : MRen c d) (δ : I.env Δ) :
    I.cenv c (I.renEnv ρ.all δ) = I.renEnv ρ.val (I.cenv d δ) :=
  I.env_ext fun B x => by
    rw [var_cenv, var_renEnv, var_renEnv, var_cenv, ρ.sq]

/-- The computational part of a substituted environment. -/
theorem cenv_substEnv {c : Comp Γ} {d : Comp Δ} (σ : MSubst c d) (δ : I.env Δ) :
    I.cenv c (I.substEnv σ.all δ) = I.substEnv σ.val (I.cenv d δ) :=
  I.env_ext fun B x => by
    rw [var_cenv, var_substEnv, var_substEnv, ← σ.sq, val_lg]

end Interpretation

end Ref

end SSA.Designated
