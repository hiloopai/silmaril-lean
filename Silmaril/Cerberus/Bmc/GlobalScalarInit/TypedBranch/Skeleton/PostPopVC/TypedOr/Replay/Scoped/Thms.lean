module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Defs
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.ScopedReplay

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped

/-- The installed inputs entail the selected conclusion with no local assumptions.
Other accepted rows hold under precisely their recorded local contexts. -/
theorem validate_sound {dag asserted table : ByteArray} {r : Result} {m : Model}
    (h : validate dag asserted table = some r) (inputs : InputsHold r.packet m) :
    TableHolds r.terms m r.table ∧ Replay.Holds r.terms m r.ref :=
  Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.ScopedReplay.validate_sound h inputs

/-- Only the sources collected by traversing the accepted parents of the
closed result are required. Local discharge does not remove such sources. -/
theorem validate_sound_on {dag asserted table : ByteArray} {r : Result} {m : Model}
    (h : validate dag asserted table = some r) (inputs : InputsOn r.packet m r.sources) :
    Replay.Holds r.terms m r.ref :=
  Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.ScopedReplay.validate_sound_on h inputs

/-- An accepted row in the same wire need not be closed. Both its local
assumptions and its computed installed support are explicit. -/
theorem validate_row {dag asserted table : ByteArray} {r : Result} {m : Model}
    {ord : Nat} {entry : Entry} (h : validate dag asserted table = some r)
    (row : r.table.lookup ord = some entry)
    (locals : ∀ a ∈ entry.context, Replay.Holds r.terms m a.2)
    (inputs : InputsOn r.packet m entry.sources) : Replay.Holds r.terms m entry.ref :=
  Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.ScopedReplay.validate_row
    h row locals inputs

open Silmaril.Logic.Smt (SE)

/-- The exact Event equality uses the same values as the guard and testers. -/
theorem event_eq (m : Model) (x y : SE) :
    eval m (eqTerm eventSort x y) ↔ eventDenote m x = eventDenote m y :=
  Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.ScopedReplay.event_eq m x y

/-- Semantic congruence for the typed guard, not acceptance of any native edge. -/
theorem event_guard_congr {m : Model} {x y : SE} (h : eval m (eqTerm eventSort x y)) :
    eval m (eventGuardTerm x) ↔ eval m (eventGuardTerm y) := by
  change m.eventGuard (eventDenote m x) ↔ m.eventGuard (eventDenote m y)
  rw [(event_eq m x y).mp h]

open GuardBinding.Semantics (Valuation Value)

/-- Local agreement with the existing typed SMT evaluator. The operand bridge
is explicit: this is not a translation theorem for the whole packet. -/
theorem recognizer_agrees {m : Model} {v : Valuation} {fuel : Nat} {operand term : Silmaril.Logic.Smt.SE}
    (h : GuardBinding.Semantics.eval v fuel term = some (.loaded (loadedDenote m operand))) :
    Replay.eval m (recognized operand) ↔ GuardBinding.Semantics.eval v (fuel + 1)
      (.list [.atom "is", .atom "h7370656369666965645f496e74", term]) = some (.bool true) := by
  change (loadedDenote m operand).isSpecified = true ↔ _
  simp [GuardBinding.Semantics.eval, h]

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped
