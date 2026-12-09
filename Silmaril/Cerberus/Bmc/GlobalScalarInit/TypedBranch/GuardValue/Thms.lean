module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.GuardValue.Defs
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.GuardValue

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.GuardValue

open GuardBinding.Semantics Silmaril.Logic.Smt

/-- The two equality-to-literal scaffolds and specified truth conversion
reduce to one comparison, without using an observed Boolean. -/
theorem normalized_eq (z k : Int) : normalized z k = decide (z = k) :=
  normalizedProof z k

/-- The source-backed value and the matched queued SMT implementation agree
on the *same specified read*. The premise `Matches` identifies translated
expressions structurally; it does not assert agreement of Boolean values. -/
theorem agrees (s : Site) {g : GuardBinding.Capture} {read : SE} (m : Decision.Matches g s.literal read)
    (v : Valuation) (h : Holds v g) {lo hi z : Int} (bounds : Decision.Bounds v lo hi)
    (h0 : lo ≤ 0) (h1 : 1 ≤ hi) (hz : Decision.InRange lo hi z) (hk : Decision.InRange lo hi s.literal)
    (load : observe v read = some (.loaded (.specified z))) :
    observe v g.positive = (s.value lo hi (.specified z)).map Value.bool := by
  rw [valueProof s lo hi z h0 h1 hz hk]
  exact Decision.decisionValue m v h bounds h0 h1 hz hk load

/-- A translated branch registers the condition and its negation. Action
masking conjoins them with the incoming guard, not with the bound facts. -/
theorem guard_pair (v : Valuation) (outer : Bool) (e : SE)
    (h : eval v 63 e = some (.bool outer)) (b : Bool)
    (g : GuardBinding.Capture) (k : Int) (read : SE)
    (m : Decision.Matches g k read) (hg : observe v g.positive = some (.bool b)) :
    observe v (GuardBinding.conj g.positive e) = some (.bool (b && outer)) ∧
    observe v (GuardBinding.conj (GuardBinding.neg g.positive) e) = some (.bool (!b && outer)) :=
  guardPairProof v outer e h b g k read m hg

/-- The two UID lookups consume the same Boolean term. Only their
structural registration is external; the value is computed in the one
valuation from the checked read and signed conversion facts. -/
theorem registered_value (s : Site) {g : GuardBinding.Capture} {read : SE}
    (reg : Registration s g.positive) (m : Decision.Matches g s.literal read)
    (v : Valuation) (h : Holds v g) {lo hi z : Int} (bounds : Decision.Bounds v lo hi)
    (h0 : lo ≤ 0) (h1 : 1 ≤ hi) (hz : Decision.InRange lo hi z) (hk : Decision.InRange lo hi s.literal)
    (load : observe v read = some (.loaded (.specified z))) :
    reg.memoryExpr.bind (observe v) = (s.value lo hi (.specified z)).map Value.bool ∧
    reg.actionGuards = some [g.positive,GuardBinding.neg g.positive] := by
  simpa [Registration.memoryExpr, Registration.actionGuards, reg.pureOccurrence,
    reg.effectOccurrence, reg.expression, reg.guards] using agrees s m v h bounds h0 h1 hz hk load

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.GuardValue
