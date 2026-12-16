module

public import Silmaril.SSA.KrishnaswamiDec16.Std.FlipAx.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Std.FlipAx

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/FlipAx.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sigD16} {k : sigD16.LTy}

/-- `flip` is not a read-only action, as (I6) reads it (`Model.ReadOnly`): its step has two
outcomes. -/
theorem not_readOnly_flip : ¬ (modelD16 𝔸).ReadOnly SEOpD16.flip :=
  proof_not_readOnly_flip

/-! ## `flip-swap`, with a variable -/

/-- The tree of `let b = flip(); r`. -/
theorem den_flip' (r : CTmD16 (thrD16 𝔸) (.sum .unit .unit :: Γ) k .reg) (γ : (modelD16 𝔸).env Γ) :
    (CTmD16.op SEOpD16.flip .unit r).den γ =
      Tree.bind (Tree.thrF (Tree.op (flipS 𝔸).ch)) ((CTmD16.lam r).den γ) :=
  proof_den_flip' r γ

theorem val_flipNot (γ : (modelD16 𝔸).env Γ) (b : (modelD16 𝔸).ty (.sum .unit .unit)) :
    (modelD16 𝔸).val flipNot ((γ, b) : (modelD16 𝔸).env (.sum .unit .unit :: Γ)) = (flipS 𝔸).swap b :=
  proof_val_flipNot γ b

theorem den_flipSwap (r : CTmD16 (thrD16 𝔸) (.sum .unit .unit :: Γ) k .reg) (γ : (modelD16 𝔸).env Γ)
    (b : (modelD16 𝔸).ty (.sum .unit .unit)) :
    (flipSwap r).den ((γ, b) : (modelD16 𝔸).env (.sum .unit .unit :: Γ)) =
      r.den ((γ, (flipS 𝔸).swap b) : (modelD16 𝔸).env (.sum .unit .unit :: Γ)) :=
  proof_den_flipSwap r γ b

/-- `b̄` under a substitution of the other variables. -/
theorem flipNot_subst {Δ : Ctx sigD16} (σ : Subst Γ Δ) :
    (flipNot (Γ := Γ)).subst σ.lift = flipNot :=
  congrArg (fun v => Tm.case v (.inr .unit) (.inl .unit)) (Tm.subst_lift_z σ)

/-- `r[b̄/b]` under a substitution of the other variables: what the closure of the axioms under
substitution asks of `flip-swap`. -/
theorem flipSwap_subst {Δ : Ctx sigD16} (r : CTmD16 (thrD16 𝔸) (.sum .unit .unit :: Γ) k .reg)
    (σ : Subst Γ Δ) : (flipSwap r).subst σ.lift = flipSwap (r.subst σ.lift) := by
  rw [flipSwap, flipSwap, CTmD16.subst_subst, CTmD16.subst_subst, Subst.cons_comp,
    Subst.lift_comp_cons, flipNot_subst]
  exact congrArg (fun τ => r.subst (τ.cons flipNot)) (Subst.wk_comp_lift σ)

/-- **`flip-swap`, with a variable**: `let b = flip(); r = let b = flip(); r[b̄/b]`, at any
precondition. -/
theorem agreeAt_flipNot (r : CTmD16 (thrD16 𝔸) (.sum .unit .unit :: Γ) k .reg)
    (P : CAssnD16 (thrD16 𝔸) Γ) :
    AgreeAtD16 (.op SEOpD16.flip .unit r) (.op SEOpD16.flip .unit (flipSwap r)) P :=
  proof_agreeAt_flipNot r P

end Std

end SSA
