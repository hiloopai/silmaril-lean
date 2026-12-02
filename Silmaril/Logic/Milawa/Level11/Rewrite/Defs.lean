module

public import Silmaril.Logic.Milawa.Level11.Goals.Partitions.Thms
public import Silmaril.Logic.Milawa.Level10.Premises.Thms

/-! Ordered Level 11 rewrite partitions at the boundary with the world rewriters. -/

@[expose] public section

namespace Silmaril.Milawa.Level11.Rewrite

open Level1 (Appeal)

/-- Checked appeals for the exact ordered vector of forced formulas. -/
structure FormulaVector (ctx : Context) (formulas : List Formula) where
  proofs : List Appeal
  claims : proofs.map Appeal.claim = formulas
  checked : Appeal.checkForest ctx proofs = true

def FormulaVector.check (ctx : Context) (formulas : List Formula) (proofs : List Appeal) :
    Option (FormulaVector ctx formulas) :=
  if claims : proofs.map Appeal.claim = formulas then
    if checked : Appeal.checkForest ctx proofs = true then some ⟨proofs, claims, checked⟩
    else none
  else none

/-- Clausification is on the entire vector. A single forced formula can
produce several clauses in the general source compiler. -/
structure ForcedBridge where
  clauses : List Formula → Option Goals
  lower : Context → List Formula → List Appeal → Option (List Appeal)

/-- The implemented Level 10 bridge for atomic PEQUAL formulas. -/
def ForcedBridge.atomic : ForcedBridge where
  clauses := List.mapM Level10.atomicForcedClause
  lower := Level10.lowerAtomicForcedList

/-- The goal projection and the production of checked formula proofs are
separate checks. -/
def ForcedBridge.lowerVector (bridge : ForcedBridge) {ctx : Context} {goals : Goals}
    (formulas : List Formula) (input : GoalVector ctx goals) :
    Option (FormulaVector ctx formulas) := do
  if bridge.clauses formulas != some goals then none else
    let witnesses ← bridge.lower ctx formulas input.proofs
    FormulaVector.check ctx formulas witnesses

/-- Goal fields projected from a source plan. Source failure reuses its original
clause as the residual and has no forced goals. -/
inductive PlanView where
  | failed (original : Clause)
  | progressed (original : Clause) (prime : Option Clause) (forced : List Formula)

def PlanView.original : PlanView → Clause
  | .failed goal | .progressed goal .. => goal

def PlanView.prime : PlanView → Option Clause
  | .failed goal => some goal
  | .progressed _ prime _ => prime

def PlanView.forced : PlanView → List Formula
  | .failed _ => []
  | .progressed _ _ forced => forced

def PlanView.progress : PlanView → Bool
  | .failed _ => false
  | .progressed .. => true

def PlanView.premises (plan : PlanView) : Level10.PlanPremises :=
  ⟨plan.prime.bind clauseFormula, plan.forced⟩

def residuals (plans : List PlanView) : Goals :=
  plans.filterMap PlanView.prime

/-- The all tactic deduplicates across the concatenation, keeping each last
occurrence. The first tactic uses the plan's own forced vector directly. -/
def forcedAll (plans : List PlanView) : List Formula :=
  Level10.keepLast (plans.flatMap PlanView.forced)

def crewriteFirstGoals (bridge : ForcedBridge) (plan : PlanView) (tail : Goals) : Option Goals :=
  (bridge.clauses plan.forced).map (fun forced => plan.prime.toList ++ (tail ++ forced))

def crewriteAllGoals (bridge : ForcedBridge) (plans : List PlanView) : Option Goals :=
  (bridge.clauses (forcedAll plans)).map (residuals plans ++ ·)

/-- Guard on the ordered goal projection of a first plan. Live world and
plan validation belongs to the lower rule before this projection. -/
def crewriteFirstProjectionOk (bridge : ForcedBridge) (plan : PlanView)
    (old current : Goals) : Bool :=
  match old with
  | [] => false
  | head :: tail =>
    plan.progress && plan.original == head && crewriteFirstGoals bridge plan tail == some current

def crewriteAllProjectionOk (bridge : ForcedBridge) (plans : List PlanView)
    (old current : Goals) : Bool :=
  !old.isEmpty && plans.any PlanView.progress && plans.map PlanView.original == old &&
    crewriteAllGoals bridge plans == some current

/-- The unchanged tail is between the optional residual and forced clauses. -/
structure FirstParts (ctx : Context) (prime : Option Clause) (tail forced : Goals) where
  residual : GoalVector ctx prime.toList
  untouched : GoalVector ctx tail
  forcedClauses : GoalVector ctx forced

def partitionFirst {ctx : Context} (prime : Option Clause) (tail forced : Goals)
    (input : GoalVector ctx (prime.toList ++ (tail ++ forced))) :
    FirstParts ctx prime tail forced :=
  let leading := input.split prime.toList (tail ++ forced)
  let suffix := leading.2.split tail forced
  ⟨leading.1, suffix.1, suffix.2⟩

/-- Both first tactics prepend one rebuilt head to the original tail appeals. -/
def rebuildFirst {ctx : Context} {original : Clause} {tail : Goals}
    (head : GoalVector ctx [original]) (untouched : GoalVector ctx tail) :
    GoalVector ctx (original :: tail) :=
  head.append untouched

structure PlanInput (ctx : Context) (plan : PlanView) where
  residual : GoalVector ctx plan.prime.toList
  forced : FormulaVector ctx plan.forced

def PlanInput.children {ctx : Context} {plan : PlanView} (input : PlanInput ctx plan) :
    List Appeal :=
  input.residual.proofs ++ input.forced.proofs

def PlanInput.bind {ctx : Context} {plan : PlanView} (input : PlanInput ctx plan) :
    Option Level10.PlanProofs :=
  plan.premises.bind input.children

inductive PlanInputs (ctx : Context) : List PlanView → Type where
  | nil : PlanInputs ctx []
  | cons {plan plans} (input : PlanInput ctx plan) (tail : PlanInputs ctx plans) :
      PlanInputs ctx (plan :: plans)

theorem residuals_cons (plan : PlanView) (plans : List PlanView) :
    residuals (plan :: plans) = plan.prime.toList ++ residuals plans := by
  cases plan with
  | failed _ => rfl
  | progressed original prime forced => cases prime <;> rfl

def routePlans {ctx : Context} {global : List Formula} (pool : FormulaVector ctx global)
    (plans : List PlanView) (proofs : GoalVector ctx (residuals plans)) :
    Option (PlanInputs ctx plans) :=
  match plans with
  | [] => some .nil
  | plan :: rest => do
    let residualVector : GoalVector ctx (plan.prime.toList ++ residuals rest) :=
      residuals_cons plan rest ▸ proofs
    let split := residualVector.split plan.prime.toList (residuals rest)
    let selected ← Level10.restoreForced plan.forced pool.proofs
    let forced ← FormulaVector.check ctx plan.forced selected
    let tail ← routePlans pool rest split.2
    return .cons ⟨split.1, forced⟩ tail

def prepareCrewriteFirst (bridge : ForcedBridge) {ctx : Context}
    (plan : PlanView) (tail forced : Goals)
    (input : GoalVector ctx (plan.prime.toList ++ (tail ++ forced))) :
    Option (PlanInput ctx plan × GoalVector ctx tail) := do
  let parts := partitionFirst plan.prime tail forced input
  let forced ← bridge.lowerVector plan.forced parts.forcedClauses
  return (⟨parts.residual, forced⟩, parts.untouched)

def prepareCrewriteAll (bridge : ForcedBridge) {ctx : Context} (plans : List PlanView)
    (forced : Goals) (input : GoalVector ctx (residuals plans ++ forced)) :
    Option (PlanInputs ctx plans) := do
  let parts := input.split (residuals plans) forced
  let pool ← bridge.lowerVector (forcedAll plans) parts.2
  routePlans pool plans parts.1

/-- UREWRITE-FIRST requires progress at the first clause and the same tail. -/
def urewriteFirstProjectionOk (result : Clause) (old current : Goals) : Bool :=
  match old with
  | [] => false
  | head :: tail => result != head && current == result :: tail

/-- The recomputed list result is in old-clause order, with one residual for
every original. The source checker separately recomputes that result. -/
def urewriteAllProjectionOk (result old current : Goals) : Bool :=
  old != result && old.length == result.length && current == result

def partitionUrewriteFirst {ctx : Context} (result : Clause) (tail : Goals)
    (input : GoalVector ctx (result :: tail)) :
    GoalVector ctx [result] × GoalVector ctx tail :=
  input.split [result] tail

/-- One checked residual per old clause in the all tactic. -/
inductive UrewriteRows (ctx : Context) : Goals → Goals → Type where
  | nil : UrewriteRows ctx [] []
  | cons {before after : Clause} {old current : Goals}
      (residual : GoalVector ctx [after]) (tail : UrewriteRows ctx old current) :
      UrewriteRows ctx (before :: old) (after :: current)

def UrewriteRows.residualProofs {ctx : Context} {old current : Goals} :
    UrewriteRows ctx old current → List Appeal
  | .nil => []
  | .cons head tail => head.proofs ++ tail.residualProofs

def partitionUrewriteAll {ctx : Context} (old current : Goals)
    (sameLength : old.length = current.length) (input : GoalVector ctx current) :
    UrewriteRows ctx old current :=
  match old, current with
  | [], [] => .nil
  | before :: old, after :: current =>
    let parts := input.split [after] current
    .cons (before := before) parts.1
      (partitionUrewriteAll old current (Nat.succ.inj sameLength) parts.2)
  | [], _ :: _ | _ :: _, [] => nomatch sameLength

end Silmaril.Milawa.Level11.Rewrite
