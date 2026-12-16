module

public import Silmaril.SSA.KrishnaswamiPoolContexts.RA.Atomic.StageExample.Defs
import Silmaril.Proofs.SSA.KrishnaswamiPoolContexts.RA.Atomic.StageExample

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/StageExample.lean
   Revision 9daa368d952fdf2143a269b7e345d5d424755cbb. See docs/ssa/ssa-v2/krishnaswami-pool-contexts.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Designated.SC

open Nom SepAlg _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)

open scoped Pointwise ProdAlg

namespace RAV.Atomic

open _root_.SSA.RAV.Atomic _root_.SSA.RAV
open _root_.SSA.RAV.Atomic.Counting

open _root_.SSA.Std (SEOpD16 SPOp SBase)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

noncomputable section

variable {Ax : Ref.CAx (iThr 𝔸)}

/-- **The derivation**, in each mode, with the rules but `ro-inv` and `eq-effect`: from `obs(⊤, ∅)`
the program exits at `x` with `postC`.  The exchange of `alloc_at` is
`c ↦ 0 ∗ obs(⊤, ∅) ∗ emp ⊢ lock(c)(0) ∗ obs(⊤, ∅)`; that of `cas` is
`obs(⊤, ∅) ∗ take[x] ⊢ put[x] ∗ (take[x] ∗ obs(⊤, ∅))`, where `put[x]` is `emp` at each result:
`lock(c)(1)` at the success and nothing at a failure.  At the exit a failure `ιl y` has `y ≠ 0`
and a part in `lock(c)(y)`, so `y = 1` (`iapp_other`). -/
theorem casOnce_der (μ : Mode) :
    SSA.Lockset.Ref.CDerOn (aSpecs (iThr 𝔸) Counting.iapp Counting.iapp_smul) (aEff (iThr 𝔸)) Ax (fun _ => CRuleD16.NoRoInv)
      (.reg μ (.arr (.sum (.base SBase.val) .unit) postC Fx.one) casOnce
        (Ref.obsA (iThr 𝔸) [] ⊤ ∅) effC) :=
  proof_casOnce_der μ

/-- **The closed statement on runs, at the program**: every hypothesis of
`CDerOn.run_triple_inst` holds.  The precondition is the empty heap; the frame is any memory. -/
theorem casOnce_run :
    RPoolTripleV (machW 𝔸 (Counting.IFam 𝔸))
      (St.init (Tree.forget ((casOnce (𝔸 := 𝔸)).den (PUnit.unit : (interp 𝔸 (Counting.IFam 𝔸)).env []))))
      ((over 𝔸).upPre {emp}) (plusW (exitQ postC (Obs.obs ⊤ ∅))) :=
  proof_casOnce_run

/-- What `casOnce_run` says of the runs.  From any memory `m` and at any view `V`, no run of the
RA pool on the machine of the stage from the program faults, and a run that exits returns
`ιr ()` or `ιl 1`. -/
theorem casOnce_returns (m : Mem 𝔸) (V : RA.View 𝔸) :
    ¬ RPoolFaults (machW 𝔸 (Counting.IFam 𝔸))
        (St.init (Tree.forget ((casOnce (𝔸 := 𝔸)).den
          (PUnit.unit : (interp 𝔸 (Counting.IFam 𝔸)).env []))), Views.init V) m ∧
      ∀ B (x : Val 𝔸 ⊕ PUnit) V' m', RPoolExitsV (machW 𝔸 (Counting.IFam 𝔸))
        (St.init (Tree.forget ((casOnce (𝔸 := 𝔸)).den
          (PUnit.unit : (interp 𝔸 (Counting.IFam 𝔸)).env []))), Views.init V) m B x V' m' →
        x = Sum.inr PUnit.unit ∨ x = Sum.inl (Val.num 1) :=
  proof_casOnce_returns m V

end

end RAV.Atomic

end SSA.Designated
