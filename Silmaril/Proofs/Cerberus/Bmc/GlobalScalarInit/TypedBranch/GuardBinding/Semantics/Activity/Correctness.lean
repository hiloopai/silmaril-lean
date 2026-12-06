module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.GuardBinding.Semantics.Activity.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.GuardBinding.Semantics.Decision.Thms
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Thms
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.Branch.Thms

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.GuardBinding.Semantics.Activity

open Silmaril.Logic.Smt
open Decision (app bv lv wireName isSpec tested condition)

@[simp] private theorem eval_bv (v : Valuation) (n : Nat) (x : String) :
    eval v (n+1) (bv x) = some (.bool (v.bool (wireName x))) := rfl
@[simp] private theorem eval_spec (v : Valuation) (n : Nat) :
    eval v (n+2) (isSpec (lv tested)) = some (.bool (v.loaded (wireName tested)).isSpecified) := rfl
@[simp] private theorem eval_unspec (v : Valuation) (n : Nat) :
    eval v (n+2) (app "is" [.atom (wireName "unspecified_Int"), lv tested]) =
      some (.bool (!(v.loaded (wireName tested)).isSpecified)) := rfl
@[simp] private theorem eval_ff (v : Valuation) (n : Nat) : eval v (n+1) ff = some (.bool false) := rfl
@[simp] private theorem eval_tt (v : Valuation) (n : Nat) : eval v (n+1) tt = some (.bool true) := rfl
@[simp] private theorem eval_neg (v : Valuation) (n : Nat) (x : SE) :
    eval v (n+1) (neg x) = (do return .bool (!(← (← eval v n x).asBool))) := rfl
@[simp] private theorem eval_conj (v : Valuation) (n : Nat) (x y : SE) :
    eval v (n+1) (conj x y) = (do
      let a ← (eval v n x).bind Value.asBool
      let b ← (eval v n y).bind Value.asBool
      return .bool (a && b)) := by
  change (do return Value.bool ((← ([x,y].mapM fun a => (eval v n a).bind Value.asBool)).all id)) = _
  simp only [List.mapM_cons, List.mapM_nil]
  generalize (eval v n x).bind Value.asBool = a
  generalize (eval v n y).bind Value.asBool = b
  cases a <;> cases b <;> simp
@[simp] private theorem eval_or (v : Valuation) (n : Nat) (xs : List SE) :
    eval v (n+1) (app "or" xs) =
      (do return .bool ((← xs.mapM fun a => (eval v n a).bind Value.asBool).any id)) := rfl

private theorem expected_eval (v : Valuation) (r : Branch.Row) :
    observe v (expectedGuard (bv condition) r) = some (.bool (match r with
      | .yes => v.bool (wireName condition)
      | .no => !(v.bool (wireName condition))
      | _ => true)) := by
  cases r <;>
    simp [observe, expectedGuard, armScope, Scope.wrap, prefixDrop, caseDrop, armDrop, disj, Value.asBool]

variable {c : TypedBranch.Capture} {o : Observations} {first : Nat}
  {u : Skeleton.Upstream} {es : List Skeleton.Emission}

theorem observedDecisionProof {k : Skeleton.Certificate c o first u es} {g : Capture}
    (rows : Matches k g) (named : g.positive = bv condition) (v : Valuation) (i : Fin Branch.Rows) :
    observed k v i = some (.bool (match Branch.Row.ofIndex i with
      | .yes => v.bool (wireName condition)
      | .no => !(v.bool (wireName condition))
      | _ => true)) := by
  rw [observed, rows i, Option.bind_some, named, expected_eval]
  cases Branch.Row.ofIndex i <;> rfl

/-- The captured drop-continuation factors have false leaves even under the
specified/unspecified case tests. No choices or memory facts are needed to
simplify these factors. -/
theorem agreesProof {k : Skeleton.Certificate c o first u es} {g : Capture} (l : Linked k g)
    (rows : Matches k g) (m : Decision.Matches g k.shape.body.compare l.guardLoad)
    (v : Valuation) (h : Holds v g) (reads : Branch.ReadValues) (thread : Preexec.ThreadId)
    (bounds : Decision.Bounds v k.shape.global.observed.lo k.shape.global.observed.hi)
    (low : k.shape.global.observed.lo ≤ 0) (high : 1 ≤ k.shape.global.observed.hi)
    (hz : Branch.signed k.shape.global reads.guard)
    (load : observe v l.guardLoad = some (.loaded (.specified reads.guard))) (i : Fin Branch.Rows) :
    observed k v i = some (.bool ((k.shape.fixed thread reads).active i)) := by
  have d := Decision.linkedDecisionValue l m v h bounds low high hz load
  have named : g.positive = bv condition := m.2.1
  have flag : v.bool (wireName condition) = k.shape.body.taken reads := by
    simpa [named, observe, Branch.Body.taken, Bool.beq_eq_decide_eq] using d
  rw [observedDecisionProof rows named, k.shape.alternate_activity, flag]
  cases Branch.Row.ofIndex i <;> rfl

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.GuardBinding.Semantics.Activity
