module

public import Silmaril.SSA.KrishnaswamiDesignations.Std.FlipAx.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Std.FlipAx

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/FlipAx.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace SC.Std

open _root_.SSA.Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy}

/-- `flip` is not a read-only action, as (I6) reads it (`Model.ReadOnly`): its step has two
outcomes. -/
theorem not_readOnly_flip : ¬ (model 𝔸).ReadOnly SEOpD16.flip :=
  proof_not_readOnly_flip

/-! ## `flip-swap`, with a variable -/

/-- The tree of `let b = flip(); r`. -/
theorem den_flip' (r : CTm (thr 𝔸) (.sum .unit .unit :: Γ) ξ.c k .reg) (γ : (model 𝔸).env Γ) :
    (CTm.op SEOpD16.flip .unit r).den γ =
      Tree.bind (Tree.thrF (Tree.op (flipS 𝔸).ch)) ((CTm.lam r).den γ) :=
  proof_den_flip' r γ

theorem val_flipNot (γ : (model 𝔸).env Γ) (b : (model 𝔸).ty (.sum .unit .unit)) :
    (model 𝔸).val flipNot ((γ, b) : (model 𝔸).env (.sum .unit .unit :: Γ)) = (flipS 𝔸).swap b :=
  proof_val_flipNot γ b

theorem den_flipSwap (r : CTm (thr 𝔸) (.sum .unit .unit :: Γ) ξ.c k .reg) (γ : (model 𝔸).env Γ)
    (b : (model 𝔸).ty (.sum .unit .unit)) :
    (flipSwap r).den ((γ, b) : (model 𝔸).env (.sum .unit .unit :: Γ)) =
      r.den ((γ, (flipS 𝔸).swap b) : (model 𝔸).env (.sum .unit .unit :: Γ)) :=
  proof_den_flipSwap r γ b

/-- `r[b̄/b]` under a substitution of the other variables: what the closure of the axioms under
substitution asks of `flip-swap`. -/
theorem flipSwap_subst {Δ : Ctx sigD16} {ζ : Comp Δ}
    (r : CTm (thr 𝔸) (.sum .unit .unit :: Γ) ξ.c k .reg) (σ : MSubst ξ ζ) :
    (flipSwap r).subst σ.liftC = flipSwap (r.subst σ.liftC) := by
  rw [flipSwap, flipSwap, Ref.CTm.subst_substTop, flipNot_subst]

/-- **`flip-swap`, with a variable**: `let b = flip(); r = let b = flip(); r[b̄/b]`, at any
precondition. -/
theorem agreeAt_flipNot (r : CTm (thr 𝔸) (.sum .unit .unit :: Γ) ξ.c k .reg)
    (P : CAssn (thr 𝔸) Γ) :
    AgreeAt (.op SEOpD16.flip .unit r) (.op SEOpD16.flip .unit (flipSwap r)) P :=
  proof_agreeAt_flipNot r P

end SC.Std

end SSA.Designated
