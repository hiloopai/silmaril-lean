module

public import Silmaril.Languages.Python.Symbolic.Response.Enumeration.Defs
import Silmaril.Proofs.Languages.Python.Symbolic.Response.Enumeration

public section
namespace Silmaril.Languages.Python.Symbolic.Response.Enumeration
open Core.Closure.Generator Machine.Response

theorem reconstruct_exact {service : Service} {before : Memory} {candidate : Candidate}
    (valid : Valid service before candidate) :
    reconstruct before candidate.value = some candidate := Proofs.reconstruct_exact valid

theorem atCode_sound {Code : Type} [Encodable Code] (present : Code → Local)
    {service : Service} {before : Memory} {index : Nat} {candidate : Candidate}
    (found : atCode present service before index = some candidate) :
    Valid service before candidate := Proofs.atCode_sound present found

theorem exact_at_encode {Code : Type} [Encodable Code] (present : Code → Local)
    {service : Service} {before : Memory} {candidate : Candidate}
    (valid : Valid service before candidate) (code : Code) (represents : present code = candidate.value) :
    atCode present service before (Encodable.encode code) = some candidate :=
  Proofs.exact_at_encode present valid code represents

theorem through_sound {Code : Type} [Encodable Code] (present : Code → Local)
    {service : Service} {before : Memory} {bound : Nat} {candidate : Candidate}
    (member : candidate ∈ through present service before bound) :
    Valid service before candidate := Proofs.through_sound present member

/-- All encoded values below the bound are tested; the entire residual answer
is reconstructed. There is no fairness premise about a supplied schedule. -/
theorem through_complete {Code : Type} [Encodable Code] (present : Code → Local)
    {service : Service} {before : Memory} {candidate : Candidate}
    (valid : Valid service before candidate) (code : Code) (represents : present code = candidate.value)
    {bound : Nat} (large : Encodable.encode code < bound) :
    candidate ∈ through present service before bound :=
  Proofs.through_complete present valid code represents large

theorem through_mono {Code : Type} [Encodable Code] (present : Code → Local)
    {service : Service} {before : Memory} {small large : Nat}
    (bounds : small ≤ large) {candidate : Candidate}
    (member : candidate ∈ through present service before small) :
    candidate ∈ through present service before large := Proofs.through_mono present bounds member

/-- Encodability concerns the incoming value only; heap and residual frame are
retained exactly, not quotiented or independently guessed. -/
theorem step_coverage {Code : Type} [Encodable Code] (present : Code → Local)
    {service : Service} {before after : Memory} {value : Local}
    (step : Machine.Response.Step service before (.value value) after)
    (encodableValue : ∃ code, present code = value) :
    ∃ bound candidate, candidate ∈ through present service before bound ∧
      candidate.value = value ∧ after = ⟨before.heap, candidate.residual⟩ :=
  Proofs.step_coverage present step encodableValue

end Silmaril.Languages.Python.Symbolic.Response.Enumeration
