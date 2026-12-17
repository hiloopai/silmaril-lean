module

import Silmaril.SSA.KrishnaswamiRunOrder.Compatibility.Standard.Thms
import Silmaril.SSA.KrishnaswamiRunOrder.Compatibility.Satisfaction.Thms
import Silmaril.SSA.KrishnaswamiRunOrder.RA.Adequacy.Thms
import Silmaril.SSA.KrishnaswamiRunOrder.Std.Stuck.Thms

/-!
Use Neel Krishnaswami's revised law table at the standard model, keeping the
historical one available. See `docs/ssa/ssa-v2/krishnaswami-run-order.md`.
-/

namespace SSA.RunOrder.SC.Std

open Designated.SC Designated.Ref
open Designated.SC.Std (prog3 exit7 lty7 eff effSem ax thr specs n1Ty n1L n1R n1Pre)
open SSA.Ref (CRuleD16)
open scoped ProdAlg

-- The same semantic equality satisfies only the revised outer table.
example : (poolEq ℕ).SatRun (effSem ℕ) (eff ℕ) (ax ℕ) true ∧
    ¬ (poolEq ℕ).Sat (effSem ℕ) (eff ℕ) (ax ℕ) true :=
  TwoLocks.separates

-- Half a lock suffices to separate four-clause refinement from refinement on runs.
example : CEqReg (Designated.SC.Std.poolEq ℕ) n1Ty (CTm.choice n1L n1R) n1R n1Pre ∧
    ¬ CEqReg (poolEq ℕ) n1Ty (CTm.choice n1L n1R) n1R n1Pre :=
  ⟨n1_le, n1_not_leR⟩

-- The heap derivation allocates 7, reads it, frees the cell, and returns 7.
-- NoDet allows all the revised laws. Neither conditional obligation fires.
example : PoolEqAtR (prog3 (𝔸 := ℕ)) exit7 (Designated.Ref.obsA (thr ℕ) [] ⊤ ∅) :=
  (CEq.poolEqAtR_std (R := fun _ => CRuleD16.NoDet)
    (fun h => (h.2.1 rfl).elim) (fun h => (h.2.2 rfl).elim) (prog3_eq true)).2.2

-- Transport that very derivation back without changing its rule set.
example : Lockset.Ref.CDerOn (specs ℕ).lift (eff ℕ) (ax ℕ) (fun _ => CRuleD16.NoDet)
    (.eqReg true lty7 prog3 exit7 (Designated.Ref.obsA (thr ℕ) [] ⊤ ∅)) :=
  (prog3_eq true).toHistorical

-- In a release/acquire context the conclusion compares ordinary outputs.
example : (SSA.RAV.overT ℕ).CtxEq (thr ℕ).sem
    (regTy lty7 (Designated.Ref.obsA (thr ℕ) [] ⊤ ∅)) ∅ (regFill prog3) (regFill exit7) :=
  RunOrder.RAV.ctxEq_thr_std (Rl := fun _ => CRuleD16.NoDet)
    (fun h => (h.2.1 rfl).elim) (fun h => (h.2.2 rfl).elim) (prog3_eq true)

-- The rule set above still cannot exchange two half-share acquisitions.
open PoolSwitch.TwoLocks (post left right pre) in
example : ¬ RunOrder.Ref.CDerOn (specs ℕ).lift (eff ℕ) (ax ℕ) (fun _ => CRuleD16.NoDet)
    (.eqReg true post left right pre) :=
  TwoLocks.not_derivable (fun h => (h.2.1 rfl).elim) (fun h => (h.2.2 rfl).elim)

end SSA.RunOrder.SC.Std
