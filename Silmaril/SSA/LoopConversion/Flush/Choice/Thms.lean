module

public import Silmaril.SSA.LoopConversion.Flush.Choice.Defs
public import Silmaril.SSA.LoopConversion.Flush.Thms
public import Silmaril.SSA.LoopConversion.Cuts.Thms

import Silmaril.Proofs.SSA.LoopConversion.FlushChoice

/-! Strict one-way simulation with a deterministic store and a nondeterministic source body. -/

public section
namespace SSA.Designated.SC.Std.Flush.Choice
open Designated.Ref SSA.Std Nom SepAlg LoopConversion
open scoped ProdAlg

noncomputable section

/-- The store synchronizes the cell with the supplied parameter. -/
theorem updates : Updates (ξ := ξ) addr rhs old synced :=
  Proofs.updates

/-- The old number has no names to retain. -/
theorem retains : Retains (ξ := ξ) addr rhs old :=
  Proofs.retains

/-- At a singleton input the store can change any old number into any new one. -/
theorem cell_exit (i j : ℕ) :
    (model ℕ).Mt.Exits (Labels.base writeParam ((), 4) (.num j)) (Heap.single 4 (.num i))
      ∅ (.num j) (Heap.single 4 (.num j)) :=
  Proofs.cell_exit i j

/-- The inputs used in the separating context satisfy the original invariant. -/
theorem admitted (i j : ℕ) : (part i, Obs.none) ∈ old.at env (.num j) :=
  Proofs.admitted i j

/-- The choice preserves the original invariant on both edges. -/
theorem either_valid : CValidLab (.prod old old) either old :=
  Proofs.either_valid

/-- The converted round preserves the synchronized invariant on feedback. -/
theorem back_valid : CValidLab (.prod old synced) back synced :=
  Proofs.back_valid

/-- After conversion the forced backedge refines the original choice. -/
theorem round_le : Labels.Ordered old (writeParam.ssubst back) (either.ssubst (Labels.edge writeParam)) :=
  Proofs.round_le

/-- All five observations transfer from the converted loop to the original. -/
theorem loop_le : Labels.Ordered old (writeParam.ssubst (.fix .stoup back)) (.fix .stoup either) :=
  Proofs.loop_le

/-- In a named pool with one thread and an idle observer, the original can return
with the given value and unchanged heap. The converted loop cannot finish. -/
theorem separation (i j : ℕ) :
    Pool.Ends (model ℕ).Mt (thr ℕ).sem observer (names i j) (start (.fix .stoup either) i j) .unit (finish i j) .unit ∧
    ¬ ∃ σ, Pool.Ends (model ℕ).Mt (thr ℕ).sem observer (names i j)
      (start (writeParam.ssubst (.fix .stoup back)) i j) .unit σ .unit :=
  Proofs.separation i j

/-- The opposite order fails on whole loops. -/
theorem not_loop_le : ¬ Labels.Ordered old (.fix .stoup either) (writeParam.ssubst (.fix .stoup back)) :=
  Proofs.not_loop_le

/-- It fails already on rounds, by the directional simulation theorem. -/
theorem not_round_le : ¬ Labels.Ordered old (either.ssubst (Labels.edge writeParam)) (writeParam.ssubst back) :=
  Proofs.not_round_le

end
end SSA.Designated.SC.Std.Flush.Choice
