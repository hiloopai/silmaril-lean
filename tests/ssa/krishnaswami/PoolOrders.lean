module

import Silmaril.SSA.KrishnaswamiPoolOrders.Thms
meta import Lean.Elab.Command

/-!
Check Neel Krishnaswami's two pool orders at the names introduced by B7.
See `docs/ssa/ssa-v2/krishnaswami-pool-orders.md`.
-/

-- Check every renamed declaration, including constructors and recursors.
open Lean in
run_cmd do
  let rows ← IO.FS.lines "docs/ssa/ssa-v2/pool-orders-names.tsv"
  unless rows.size == 245 do throwError "Incomplete pool-order table"
  let mut seen : NameHashSet := {}
  for row in rows[1:] do
    let [source, target, old, _] := row.splitOn "\t" | throwError "Bad row"
    let name := source.toName.replacePrefix `SSA `SSA.PoolOrders
    if seen.contains name || source == old then throwError "Invalid rename {name}"
    seen := seen.insert name
    let actual ← Elab.Command.liftCoreM <| realizeGlobalConstNoOverload (mkIdent name)
    let original ← getConstInfo target.toName
    if actual != original.name then
      let aliasInfo ← getConstInfo actual
      unless actual == name && aliasInfo.levelParams == original.levelParams &&
          aliasInfo.type == original.type do
        throwError "Wrong signature for {name}"

namespace SSA.PoolOrders

open SSA.Designated.SC.Std (eff effSem ax thr n1Pre n1L n1R prog3 exit7 lty7 specs)
open scoped ProdAlg

-- Forgetting possible stuckness loses information even at two valid endpoints.
example : SC.PoolLeAtS (n1L (𝔸 := ℕ)) n1R n1Pre ∧
    ¬ SC.PoolLeAt (n1L (𝔸 := ℕ)) n1R n1Pre := by
  obtain ⟨hl, hr, hs⟩ := Designated.SC.Std.ceqReg_poolEq_le_iff.mp (SC.Std.n1_le (𝔸 := ℕ))
  exact ⟨hs, fun h => SC.Std.n1_not_leR (SC.Std.ceqReg_poolEq_le_iff.mpr ⟨hl, hr, h⟩)⟩

-- Allocate, read and free 7. Transport the resulting equality to the weaker order.
example : SC.PoolEqAtS (prog3 (𝔸 := ℕ)) exit7 (Designated.Ref.obsA (thr ℕ) [] ⊤ ∅) := by
  let 𝒪 := (specs ℕ).lift (T := thr ℕ)
  have derivation : RunOrder.Ref.CDerOn (Sg := 𝒪) (eff ℕ) (ax ℕ)
      (fun _ => SSA.Ref.CRuleD16.NoDet)
      (.eqReg true lty7 prog3 exit7 (Designated.Ref.obsA (thr ℕ) [] ⊤ ∅)) :=
    RunOrder.SC.Std.prog3_eq true
  exact SC.PoolEqAt.poolEqAtS
    (SC.Std.CEq.poolEqAt_std (R := fun _ => SSA.Ref.CRuleD16.NoDet)
      (fun h => (h.2.1 rfl).elim) (fun h => (h.2.2 rfl).elim) derivation).2.2

-- The revised fourteen thread and lock laws hold in each order.
example : Ref.PoolThreadLaws (thr ℕ) (effSem ℕ) (eff ℕ) ∧
    Ref.PoolThreadLawsS (thr ℕ) (effSem ℕ) (eff ℕ) :=
  ⟨SC.Std.poolThreadLaws_std, SC.Std.poolThreadLawsS_std⟩

-- In the RA theorem the run equality belongs to the underlying SC machine.
example : (Ref.eqPool (T := thr ℕ) (SSA.RAV.overT ℕ)).SatRun (effSem ℕ) (eff ℕ) (ax ℕ) true :=
  Ref.sat_eqPool_ra (SSA.RAV.overT ℕ)
    (fun h v w => Designated.SC.Std.teqAt_ax h v w) Designated.SC.Std.not_blocked

end SSA.PoolOrders
