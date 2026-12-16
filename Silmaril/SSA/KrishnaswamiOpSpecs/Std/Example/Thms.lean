module

public import Silmaril.SSA.KrishnaswamiDesignations.Std.Example.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.Closed.Thms
import Silmaril.Proofs.SSA.KrishnaswamiOpSpecs.Std.Example

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/Example.lean
   Revision db2bf41d12833a510b8ee1587ae99ffde24d850b. See docs/ssa/ssa-v2/krishnaswami-op-specs.md. -/

@[expose] public section

namespace SSA.Specified

open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg _root_.SSA.Specified.Ref

open scoped Pointwise ProdAlg

namespace SC.Std

open _root_.SSA.Std (SBase eff19BA eff1c9BA)
open _root_.SSA.Designated.SC.Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {Ax : Designated.Ref.CAx (thr 𝔸)}

/-- The child, in each mode: from `obs(0, ∅) ∗ x ↦ 0` it exits with `obs(0, ∅) ∗ x ↦ 1`. -/
theorem child1_der (μ : Mode) :
    CDerOn (specs 𝔸).lift (eff 𝔸) Ax (fun _ => CRuleD16.NoEqEffect) (.reg μ
      (.arr .unit ((Designated.Ref.obsA (thr 𝔸) [.unit, Ty.base SBase.loc] 0 ∅).star
        (cellF .z 1).wk.assn) Fx.one)
      child1 ((Designated.Ref.obsA (thr 𝔸) [Ty.base SBase.loc] 0 ∅).star (cellF .z 0).assn) eff1c9BA) :=
  proof_child1_der μ

/-- The program, in each mode: from `obs(⊤, ∅)` it exits at `v` with
`obs(⊤, ∅) ∗ (v = 1 ∧ emp)`. -/
theorem prog1_der (μ : Mode) :
    CDerOn (specs 𝔸).lift (eff 𝔸) Ax (fun _ => CRuleD16.NoEqEffect) (.reg μ
      (.arr (Ty.base SBase.val) ((Designated.Ref.obsA (thr 𝔸) [Ty.base SBase.val] ⊤ ∅).star post1) Fx.one)
      prog1 (Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅) eff19BA) :=
  proof_prog1_der μ

end

end SC.Std

end SSA.Specified
