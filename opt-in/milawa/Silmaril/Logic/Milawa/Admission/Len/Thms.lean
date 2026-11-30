module

public import Silmaril.Logic.Milawa.Admission.Len.Defs
import Silmaril.Proofs.Logic.Milawa.Admission.Len
import Silmaril.Proofs.Logic.Milawa.Admission.Extension
import Silmaril.Proofs.Logic.Milawa.Admission

public section

namespace Silmaril.Milawa.Admission.Len

/-- Structural tail recursion realizes the exact source body under base compatibility. -/
theorem realizes {event : DefineEvent} {prior : Interpretation}
    (base : prior.BaseCompatible) (shape : sourceShape event = true) :
    event.Realizes (event.assign run prior) :=
  Proofs.realizes base shape

/-- The concrete tail recursion realizes the exact translated LEN body, including atoms
and improper lists. The accepted event separately carries the checked termination appeals. -/
theorem admit_valid {event : DefineEvent} {state next : State} {prior : Interpretation}
    (model : state.ValidModel prior) (fresh : event.freshSignature state = true)
    (shape : sourceShape event = true) (accepted : event.admit state = .ok next) :
    event.Realizes (event.assign run prior) ∧ event.equation.Valid (event.assign run prior) ∧
      next.ValidModel (event.assign run prior) :=
  let realized := realizes model.2.1 shape
  ⟨realized, Admission.Proofs.define_admit_equation_valid realized accepted,
    (Admission.Proofs.assignment_sound model fresh realized accepted).2⟩

/-- The original RANK measure is recognized on every input in a rank-compatible model. -/
theorem rank_recognized {interpret : Interpretation} (ordinal : interpret.OrdinalCompatible)
    (rank : ∀ x, interpret "RANK" [x] = .nat x.rank) (x : Object) :
    interpret "ORDP" [interpret "RANK" [x]] = .symbol "T" :=
  Proofs.rank_recognized ordinal rank x

/-- The live CONSP branch gives the exact source ORD decrease on the CDR argument. -/
theorem rank_decreases {interpret : Interpretation} (base : interpret.BaseCompatible)
    (ordinal : interpret.OrdinalCompatible)
    (rank : ∀ x, interpret "RANK" [x] = .nat x.rank)
    (x : Object) (live : interpret "CONSP" [x] ≠ .nil) :
    interpret "ORD<" [interpret "RANK" [interpret "CDR" [x]], interpret "RANK" [x]] = .symbol "T" :=
  Proofs.rank_decrease base ordinal rank x live

/-- The admitted profile has one guarded recursive call, with these ordered obligations. -/
theorem source_obligations {event : DefineEvent} (shape : sourceShape event = true) :
    event.obligations = terminationFormulas :=
  Proofs.source_obligations shape

/-- Independent validity of the exact termination formulas under the displayed RANK
assignment. Admission still requires the original checked appeals. -/
theorem obligations_valid_of_rank {event : DefineEvent} {interpret : Interpretation}
    (shape : sourceShape event = true) (base : interpret.BaseCompatible)
    (ordinal : interpret.OrdinalCompatible) (rank : ∀ x, interpret "RANK" [x] = .nat x.rank) :
    ∀ f ∈ event.obligations, f.Valid interpret :=
  Proofs.obligations_valid_of_rank shape base ordinal rank

end Silmaril.Milawa.Admission.Len
