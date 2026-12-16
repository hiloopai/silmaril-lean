module

public import Silmaril.SSA.KrishnaswamiDec16.Std.FlipAx.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.MetaTerm.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.Sound.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.MetaEff.Thms
public import Silmaril.SSA.Krishnaswami9BA.Std.AxAgree.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/FlipAx.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy}

/-! ## `flip-swap`, with a variable -/

/-- The tree of `let b = flip(); r`. -/
theorem den_flip'9BA (r : CTm9BA (thrD16 𝔸) (.sum .unit .unit :: Γ) ξ.c k .reg) (γ : (modelD16 𝔸).env Γ) :
    (CTm9BA.op SEOpD16.flip .unit r).den γ =
      Tree.bind (Tree.thrF (Tree.op (flipS 𝔸).ch)) ((CTm9BA.lam r).den γ) :=
  den_flip9BA (I := modelD16 𝔸) r γ

/-- `b̄` over the computational variables, as a logical term. -/
theorem flipNot_lg : Tm.lg (c := ξ.c (A := .sum .unit .unit)) flipNot = flipNot := rfl

/-- `r[b̄/b]`, for `b` the newest variable of `r`. -/
noncomputable def flipSwap9BA (r : CTm9BA (thrD16 𝔸) (.sum .unit .unit :: Γ) ξ.c k .reg) :
    CTm9BA (thrD16 𝔸) (.sum .unit .unit :: Γ) ξ.c k .reg :=
  r.substTop flipNot

theorem den_flipSwap9BA (r : CTm9BA (thrD16 𝔸) (.sum .unit .unit :: Γ) ξ.c k .reg) (γ : (modelD16 𝔸).env Γ)
    (b : (modelD16 𝔸).ty (.sum .unit .unit)) :
    (flipSwap9BA r).den ((γ, b) : (modelD16 𝔸).env (.sum .unit .unit :: Γ)) =
      r.den ((γ, (flipS 𝔸).swap b) : (modelD16 𝔸).env (.sum .unit .unit :: Γ)) := by
  rw [flipSwap9BA, CTm9BA.den_substTop, flipNot_lg, val_flipNot]

/-- `r[b̄/b]` under a substitution of the other variables: what the closure of the axioms under
substitution asks of `flip-swap`. -/
theorem flipSwap_subst9BA {Δ : Ctx sigD16} {ζ : Comp Δ}
    (r : CTm9BA (thrD16 𝔸) (.sum .unit .unit :: Γ) ξ.c k .reg) (σ : MSubst ξ ζ) :
    (flipSwap9BA r).subst σ.liftC = flipSwap9BA (r.subst σ.liftC) := by
  rw [flipSwap9BA, flipSwap9BA, CTm9BA.subst_substTop, flipNot_subst]

end Std

end SSA
