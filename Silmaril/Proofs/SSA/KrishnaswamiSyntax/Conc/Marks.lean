module

public import Silmaril.SSA.KrishnaswamiSyntax.Conc.Marks.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/Marks.lean
   Revision 146c6de8f986ac823e6d6bff7aee3a5f86d5a283. See docs/ssa/ssa-v2/krishnaswami-syntax.md. -/

public section

namespace SSA.Interpreted

open _root_.SSA.Ref

variable {S : Sig}

namespace Ref

open Nom

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type} [NomSepAlg 𝔸 W]

namespace Interpretation

variable (I : Interpretation 𝔸 S W) {Γ Δ : Ctx S} {A : S.Ty}

theorem proof_cenv_g (c : Comp Γ) (γ : I.env Γ) (a : I.ty A) :
    I.cenv (c.g (A := A)) ((γ, a) : I.env (A :: Γ)) = I.cenv c γ :=
  I.env_ext fun B x => by
    show I.var x (I.renEnv (c.incl.comp Ren.wk) ((γ, a) : I.env (A :: Γ))) =
      I.var x (I.renEnv c.incl γ)
    rw [var_renEnv, var_renEnv]
    rfl

end Interpretation

end Ref

end SSA.Interpreted
