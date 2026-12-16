module

public import Silmaril.SSA.Krishnaswami.Std.Example.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Std.Fml.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.Closed.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Std.Example

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/Example.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg Ref

open scoped Pointwise ProdAlg

namespace Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {Ax : Ref.CAx (thr 𝔸)}

/-- The child, in each mode: from `obs(0, ∅) ∗ x ↦ 0` it exits with `obs(0, ∅) ∗ x ↦ 1`. -/
theorem child1_derRev (μ : Mode) :
    CDerOnRev (specs 𝔸) (effRev 𝔸) Ax CRuleRev.NoEqEffect (.reg μ
      (.arr .unit ((Ref.obsA (thr 𝔸) [.unit, Ty.base SBase.loc] 0 ∅).star
        (cellF .z 1).wk.assn) Fx.one)
      child1 ((Ref.obsA (thr 𝔸) [Ty.base SBase.loc] 0 ∅).star (cellF .z 0).assn) eff1c) :=
  proof_child1_derRev μ

/-- The program, in each mode: from `obs(⊤, ∅)` it exits at `v` with
`obs(⊤, ∅) ∗ (v = 1 ∧ emp)`. -/
theorem prog1_derRev (μ : Mode) :
    CDerOnRev (specs 𝔸) (effRev 𝔸) Ax CRuleRev.NoEqEffect (.reg μ
      (.arr (Ty.base SBase.val) ((Ref.obsA (thr 𝔸) [Ty.base SBase.val] ⊤ ∅).star post1) Fx.one)
      prog1 (Ref.obsA (thr 𝔸) [] ⊤ ∅) eff1) :=
  proof_prog1_derRev μ

end

end Std

end SSA
