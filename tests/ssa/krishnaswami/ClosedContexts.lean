module

import Silmaril.SSA.KrishnaswamiClosedRuns.Thread.PoolAdequacyR.Thms
import Silmaril.SSA.RunCong.Closed.Examples.Thms
import Silmaril.SSA.RunCong.Holed.Defs
import Silmaril.SSA.KrishnaswamiOpSpecs.Std.ModelBlock.Thms
meta import Lean.Elab.Command

/-! Neel Krishnaswami's 990f4482 grammar and closed observations.
The N6 comparison on open pools comes from Silmaril. -/

namespace SSA.ClosedRuns.Example

open Nom SepAlg Pool Refinement.NaturalOrder.N6
open scoped ProdAlg

-- The filling types agree even though the two inductive grammars differ.
example : @V4b3f8f5b.SC.Pool.Fill.HasRuns = @Pool.Fill.HasRuns := rfl

local notation "M" => Ref.ModelD16.Mt (Std.modelD16 ℕ)
local notation "PartH" => Part ℕ (Heap ℕ) (Std.Fml ℕ)

local instance : SepAlg (Tok ℕ (Std.Fml ℕ)) := NomSepAlg.toSepAlg ℕ

-- The hypothetical nonzero reply at join rules out every threadwise post.
-- The actual fork/join and immediate return have the same nonfaulting
-- scheduler observations in every compatible frame.
example (l : ℕ) {D : Finset ℕ} {Q : Finset ℕ → Set (PUnit × PartH)}
    {f w : Heap ℕ} (hj : Join (Heap.single l (.num 0)) f w) :
    ¬ (M).SafeDRev Std.Fml.sem Q (fun _ => ∅) D (program l) (Heap.single l (.num 0), emp) ∧
      (M).withSched.outPlus (run (St.init (program l).forget)) w =
        (M).withSched.outPlus (run (St.init (Tree.ret PUnit.unit))) w ∧
      ¬ (M).withSched.Faults (run (St.init (program l).forget)) w := by
  let K : Finset ℕ := insert l (supp f)
  have hl : l ∈ K := Finset.mem_insert_self _ _
  have hh : supp (Heap.single l (Val.num 0)) ⊆ K := by
    rw [Heap.supp_single, Val.supp_num]
    exact Finset.singleton_subset_iff.mpr hl
  have obs := V4b3f8f5b.SC.Pool.EquivRet.outPlus_closed_runs Std.mt_equivariantD16
    Std.mt_noInventD16 Heap.w1 Designated.SC.Std.mt_not_blocked
    (RunCong.Closed.Examples.n6_equiv hl) hh (Finset.subset_insert _ _) hj
  rw [Tree.forget_ret] at obs
  exact ⟨not_safe, obs⟩

end SSA.ClosedRuns.Example

open Lean in
run_cmd do
  let env ← getEnv
  let root := `Silmaril.SSA.KrishnaswamiClosedRuns.Thread
  let check (name owner : Name) : Elab.Command.CommandElabM Unit := do
    let some idx := env.getModuleIdxFor? name | throwError "Missing {name}"
    unless env.header.moduleNames[idx.toNat]! == owner do throwError "Unexpected owner of {name}"
  let groups : List (Name × List Name) := [
    (`PoolHolesRuns.Defs, [`Fill.HasRuns, `HoledRuns]),
    (`PoolHolesRuns.Thms, [
      `HoledRuns.valid, `HoledRuns.leR, `HoledRuns.equivR, `Fill.Has.hasRuns, `Holed.holedRuns]),
    (`PoolAdequacyR.Defs, [`Fill.CtxLeRuns, `Fill.CtxEqRuns]),
    (`PoolAdequacyR.Thms, [
      `LeR.exitsTo_closed_runs, `LeR.diverges_closed_runs, `LeR.blocked_closed_runs,
      `LeRet.out_closed_runs, `LeRet.outPlus_closed_runs, `EquivRet.outPlus_closed_runs,
      `LeRet.outPlus_closed, `EquivRet.outPlus_closed, `Fill.ctxLeR_runs, `Fill.ctxEqR_runs,
      `Fill.CtxEqRuns.holed, `Fill.CtxEqRuns.out_eq, `Fill.CtxLeRuns.ctxLeR, `Fill.CtxEqRuns.ctxEqR])]
  for (owner, names) in groups do
    for n in names do check (`SSA.V4b3f8f5b.SC.Pool ++ n) (root ++ owner)
  check `SSA.V4b3f8f5b.Machine.out_eq_map_outPlus (root ++ `PoolAdequacyR.Thms)
  check `SSA.Pool.HoledRuns `Silmaril.SSA.RunCong.Holed.Defs
  check `SSA.Pool.EquivRet.outPlus_closed_runs `Silmaril.SSA.RunCong.Closed.Thms
  check `SSA.Pool.EquivRet.outPlus_closed `Silmaril.SSA.KrishnaswamiPoolContexts.Thread.PoolAdequacyR.Thms
