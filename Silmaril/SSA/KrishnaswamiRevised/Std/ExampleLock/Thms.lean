module

public import Silmaril.SSA.Krishnaswami.Std.ExampleLock.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Std.Fml.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.Closed.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Std.ExampleLock

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/ExampleLock.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg Ref

open scoped Pointwise ProdAlg

namespace Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {Ax : Ref.CAx (thr 𝔸)}

theorem halfF_assnRev : (halfF (𝔸 := 𝔸)).assn =
    lockARev (1 / 2) half_pos' half_le_one (.var .z) lockR.wk :=
  proof_halfF_assnRev

/-- The child, in each mode: from `obs(1, ∅) ∗ lock_½(ℓ, x ↦ −)` it exits with the same. -/
theorem child2_derRev (μ : Mode) :
    CDerOnRev (specs 𝔸) (effRev 𝔸) Ax CRuleRev.NoEqEffect (.reg μ
      (.arr .unit ((Ref.obsA (thr 𝔸) [.unit, Ty.base SBase.lck, Ty.base SBase.loc]
        ((1 : ℕ) : WithTop ℕ) ∅).star halfF.wk.assn) Fx.one)
      child2 ((Ref.obsA (thr 𝔸) [Ty.base SBase.lck, Ty.base SBase.loc]
        ((1 : ℕ) : WithTop ℕ) ∅).star halfF.assn) eff2c) :=
  proof_child2_derRev μ

/-- The main thread after its `acquire` and the rule `∃`, over the value `v'` of the cell. -/
theorem rest2W_derRev (μ : Mode) :
    CDerOnRev (specs 𝔸) (effRev 𝔸) Ax CRuleRev.NoEqEffect (.reg μ
      (LTyR.wk (LTyR.wk (LTyR.wk (LTyR.wk (.arr (Ty.base SBase.val)
        ((Ref.obsA (thr 𝔸) [Ty.base SBase.val] ⊤ ∅).star post2) Fx.one)))))
      rest2W
      ((liftA (thr 𝔸) (pt (.var (.s (.s (.s .z)))) (.var .z))).star
        (((Ref.obsA (thr 𝔸) _ ⊤ (insert 0 ∅)).star
          (heldARev (1 / 2) half_pos' half_le_one (.var (.s (.s .z))) lockR.wk.wk.wk)).star
          (handle (.var (.s .z)) halfF.wk.wk)))
      (Fx.both Fx.one (Fx.both Fx.nbOnly (Fx.both Fx.none
        (Fx.both Fx.nbOnly (Fx.both Fx.detNb Fx.one)))))) :=
  proof_rest2W_derRev μ

/-- The program, in each mode: from `obs(⊤, ∅)` it exits with `obs(⊤, ∅) ∗ emp`. -/
theorem prog2_derRev (μ : Mode) :
    CDerOnRev (specs 𝔸) (effRev 𝔸) Ax CRuleRev.NoEqEffect (.reg μ
      (.arr (Ty.base SBase.val) ((Ref.obsA (thr 𝔸) [Ty.base SBase.val] ⊤ ∅).star post2) Fx.one)
      prog2 (Ref.obsA (thr 𝔸) [] ⊤ ∅) eff2) :=
  proof_prog2_derRev μ

end

end Std

end SSA
