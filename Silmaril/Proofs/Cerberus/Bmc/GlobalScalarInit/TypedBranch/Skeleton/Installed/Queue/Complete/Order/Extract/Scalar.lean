module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Defs
public import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Lookup

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Proofs
open Packet Relations Event WitnessSmt InstalledOrder

/-- For any index the base branch preserves the whole writer.
Only an unspecified writer invokes the interpreted bounds. -/
theorem condition_iff {c : Extension} {u v : Term .payload} (idx l h : Term .int)
    {r w : Loaded Int} (hr : eval c u = Payload.base (.integer r))
    (hw : eval c v = Payload.base (.integer w)) :
    eval c (condition u v idx l h) = true ↔ ScalarAgreement (eval c l) (eval c h) r w := by
  unfold eval Term.eval at *
  simp only [condition,Term.run,hr,hw,Unary.act,Payload.isBase,Payload.getBase,
    Base.isInt,Base.getInt,ite_true,Bool.true_and]
  cases w <;> cases r <;>
    simp [ScalarAgreement,Loaded.spec,Loaded.payload,Ty.equal,Payload.equal]
  exact and_congr decide_eq_true_iff decide_eq_true_iff

theorem allows_iff (u : View) (i j : Rank) :
    u.fixed.value.Allows i j ↔
      ScalarAgreement (-2147483648) 2147483647 (u.row i).payload (u.row j).payload := by
  let r := (u.row i).payload
  let w := (u.row j).payload
  change (if (!w.spec) = true ∨ (!w.spec) = true then
    r.spec = true ∧ some (decide (-2147483648 ≤ r.payload 0 ∧ r.payload 0 ≤ 2147483647)) ≠ some false
    else decide (r = w) = true) ↔ ScalarAgreement _ _ r w
  cases w <;> cases r <;> simp [ScalarAgreement,Loaded.spec,Loaded.payload]
  exact decide_eq_true_iff

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Proofs
