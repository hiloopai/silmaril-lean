module

public import Silmaril.Languages.Python.Symbolic.Response.Enumeration.Defs
import Silmaril.Languages.Python.Symbolic.Response.Thms

public section
namespace Silmaril.Languages.Python.Symbolic.Response.Enumeration.Proofs
open Core.Closure.Generator Machine.Response

theorem reconstruct_exact {service : Service} {before : Memory} {candidate : Candidate}
    (valid : Valid service before candidate) :
    reconstruct before candidate.value = some candidate := by
  rcases candidate with ⟨active, value, residual⟩
  rcases valid with ⟨suspended, _, _, _, defined⟩
  simp [reconstruct, suspended, defined, Except.toOption]

theorem atCode_sound {Code : Type} [Encodable Code] (present : Code → Local)
    {service : Service} {before : Memory} {index : Nat} {candidate : Candidate}
    (found : atCode present service before index = some candidate) :
    Valid service before candidate := by
  unfold atCode at found
  cases decoded : Encodable.decode (α := Code) index with
  | none => simp [decoded] at found
  | some code =>
    cases rebuilt : reconstruct before (present code) with
    | none => simp [decoded, rebuilt] at found
    | some result =>
      by_cases accepted : check service before result = true
      · have same : result = candidate := by simpa [decoded, rebuilt, accepted] using found
        subst candidate
        exact (check_iff_valid ..).mp accepted
      · simp [decoded, rebuilt, accepted] at found

theorem exact_at_encode {Code : Type} [Encodable Code] (present : Code → Local)
    {service : Service} {before : Memory} {candidate : Candidate}
    (valid : Valid service before candidate) (code : Code) (represents : present code = candidate.value) :
    atCode present service before (Encodable.encode code) = some candidate := by
  simp [atCode, Encodable.encodek, represents, reconstruct_exact valid,
    (check_iff_valid ..).mpr valid]

theorem through_sound {Code : Type} [Encodable Code] (present : Code → Local)
    {service : Service} {before : Memory} {bound : Nat} {candidate : Candidate}
    (member : candidate ∈ through present service before bound) :
    Valid service before candidate := by
  obtain ⟨index, _, found⟩ := List.mem_filterMap.mp member
  exact atCode_sound present found

/-- An explicit numerical bound, not an assumption that a schedule is fair. -/
theorem through_complete {Code : Type} [Encodable Code] (present : Code → Local)
    {service : Service} {before : Memory} {candidate : Candidate}
    (valid : Valid service before candidate) (code : Code) (represents : present code = candidate.value)
    {bound : Nat} (large : Encodable.encode code < bound) :
    candidate ∈ through present service before bound := by
  exact List.mem_filterMap.mpr ⟨Encodable.encode code, List.mem_range.mpr large,
    exact_at_encode present valid code represents⟩

theorem through_mono {Code : Type} [Encodable Code] (present : Code → Local)
    {service : Service} {before : Memory} {small large : Nat}
    (bounds : small ≤ large) {candidate : Candidate}
    (member : candidate ∈ through present service before small) :
    candidate ∈ through present service before large := by
  obtain ⟨index, visited, found⟩ := List.mem_filterMap.mp member
  exact List.mem_filterMap.mpr ⟨index,
    List.mem_range.mpr (Nat.lt_of_lt_of_le (List.mem_range.mp visited) bounds), found⟩

theorem step_coverage {Code : Type} [Encodable Code] (present : Code → Local)
    {service : Service} {before after : Memory} {value : Local}
    (step : Machine.Response.Step service before (.value value) after)
    (encodableValue : ∃ code, present code = value) :
    ∃ bound candidate, candidate ∈ through present service before bound ∧
      candidate.value = value ∧ after = ⟨before.heap, candidate.residual⟩ := by
  obtain ⟨candidate, valid, reply, residual⟩ := candidate_complete step
  have same : value = candidate.value := Reply.value.inj reply
  obtain ⟨code, represents⟩ := encodableValue
  exact ⟨Encodable.encode code + 1, candidate,
    through_complete present valid code (represents.trans same) (Nat.lt_succ_self _), same.symm, residual⟩

end Silmaril.Languages.Python.Symbolic.Response.Enumeration.Proofs
