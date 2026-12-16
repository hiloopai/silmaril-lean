module

public import Silmaril.SSA.KrishnaswamiDesignations.Std.ExampleLock.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.Closed.Thms
import Silmaril.Proofs.SSA.KrishnaswamiOpSpecs.Std.ExampleLock

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/ExampleLock.lean
   Revision db2bf41d12833a510b8ee1587ae99ffde24d850b. See docs/ssa/ssa-v2/krishnaswami-op-specs.md. -/

@[expose] public section

namespace SSA.Specified

open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg _root_.SSA.Specified.Ref

open scoped Pointwise ProdAlg

namespace SC.Std

open _root_.SSA.Std (half_pos' half_le_one SBase eff29BA eff2c9BA)
open _root_.SSA.Designated.SC.Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {Ax : Designated.Ref.CAx (thr 𝔸)}

/-- The child, in each mode: from `obs(1, ∅) ∗ lock_½(ℓ, x ↦ −)` it exits with the same. -/
theorem child2_der (μ : Mode) :
    CDerOn (specs 𝔸).lift (eff 𝔸) Ax (fun _ => CRuleD16.NoEqEffect) (.reg μ
      (.arr .unit ((Designated.Ref.obsA (thr 𝔸) [.unit, Ty.base SBase.lck, Ty.base SBase.loc]
        ((1 : ℕ) : WithTop ℕ) ∅).star halfF.wk.assn) Fx.one)
      child2 ((Designated.Ref.obsA (thr 𝔸) [Ty.base SBase.lck, Ty.base SBase.loc]
        ((1 : ℕ) : WithTop ℕ) ∅).star halfF.assn) eff2c9BA) :=
  proof_child2_der μ

/-- The main thread after its `acquire` and the rule `∃`, over the value `v'` of the cell. -/
theorem rest2W_der (μ : Mode) :
    CDerOn (specs 𝔸).lift (eff 𝔸) Ax (fun _ => CRuleD16.NoEqEffect) (.reg μ
      (LTyR.wk (LTyR.wk (LTyR.wk (LTyR.wk (.arr (Ty.base SBase.val)
        ((Designated.Ref.obsA (thr 𝔸) [Ty.base SBase.val] ⊤ ∅).star post2) Fx.one)))))
      rest2W
      ((liftA (thr 𝔸) (pt (.var (.s (.s (.s .z)))) (.var .z))).star
        (((Designated.Ref.obsA (thr 𝔸) _ ⊤ (insert 0 ∅)).star
          (heldA (1 / 2) half_pos' half_le_one (.var (.s (.s .z))) lockR.wk.wk.wk)).star
          (handle (.var (.s .z)) halfF.wk.wk)))
      (Fx.both Fx.one (Fx.both Fx.nbOnly (Fx.both Fx.none
        (Fx.both Fx.nbOnly (Fx.both Fx.detNb Fx.one)))))) :=
  proof_rest2W_der μ

/-- The program, in each mode: from `obs(⊤, ∅)` it exits with `obs(⊤, ∅) ∗ emp`. -/
theorem prog2_der (μ : Mode) :
    CDerOn (specs 𝔸).lift (eff 𝔸) Ax (fun _ => CRuleD16.NoEqEffect) (.reg μ
      (.arr (Ty.base SBase.val) ((Designated.Ref.obsA (thr 𝔸) [Ty.base SBase.val] ⊤ ∅).star post2) Fx.one)
      prog2 (Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅) eff29BA) :=
  proof_prog2_der μ

end

end SC.Std

end SSA.Specified
