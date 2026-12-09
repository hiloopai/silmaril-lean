module

public import NinjaSound
public import integration.Certificate
public import Silmaril.Machine.BNIL.Integration.Thms

public section

namespace BnilVarint.Integration

open Silmaril.Machine.BNIL Ninja Silmaril.Machine.BNIL.Integration

variable {root : Lean.Json} {ll ml hl : Lift}
  {llProgram mlProgram hlProgram : Program} {l : MemoryLayout}

/-- Three decoded executions and three imported executions exist and all
return the measured group count, preserving every byte and trace event. -/
theorem checked_length (ok : Checked root ll ml hl llProgram mlProgram hlProgram)
    (link : LengthLinked ll ml hl)
    (valid : l.valid = true) (tag x sp : UInt64) (s : State) :
    let c := Invocation.mk tag 3 [x, sp]
    let out := Except.ok (ε := String) (Agreement.measured x, s)
    ExactPair (Exec ll l c s) (Agreement.Exec llProgram l c s) out ∧
    ExactPair (Exec ml l c s) (Agreement.Exec mlProgram l c s) out ∧
    ExactPair (Exec hl l c s) (Agreement.Exec hlProgram l c s) out := by
  obtain ⟨_, _, sa, rfl⟩ := checkedImport_spec ok.1
  obtain ⟨_, _, sb, rfl⟩ := checkedImport_spec ok.2.1
  obtain ⟨_, _, sd, rfl⟩ := checkedImport_spec ok.2.2
  exact ⟨length_pair sa valid (.inl link.1) tag x sp s,
    length_pair sb valid (.inr (.inl link.2.1)) tag x sp s,
    length_pair sd valid (.inr (.inr link.2.2)) tag x sp s⟩

/-- The common observation includes the first fault or the complete state
with one or two stores in execution order. -/
theorem checked_put (ok : Checked root ll ml hl llProgram mlProgram hlProgram)
    (link : PutLinked ll ml hl)
    (valid : l.valid = true) (tag addr x sp : UInt64) (s : State) (small : x ≤ 16383) :
    let c := Invocation.mk tag 0 [addr, x, sp]
    let out := Agreement.putShort l tag addr x s
    ExactPair (Exec ll l c s) (Agreement.Exec llProgram l c s) out ∧
    ExactPair (Exec ml l c s) (Agreement.Exec mlProgram l c s) out ∧
    ExactPair (Exec hl l c s) (Agreement.Exec hlProgram l c s) out := by
  obtain ⟨_, _, sa, rfl⟩ := checkedImport_spec ok.1
  obtain ⟨_, _, sb, rfl⟩ := checkedImport_spec ok.2.1
  obtain ⟨_, _, sd, rfl⟩ := checkedImport_spec ok.2.2
  exact ⟨put_pair sa valid (.inl link.1) tag addr x sp s small,
    put_pair sb valid (.inr (.inl link.2.1)) tag addr x sp s small,
    put_pair sd valid (.inr (.inr link.2.2)) tag addr x sp s small⟩

/-- Any finite mix of the two ABIs shares llProgram unique outcome at all six
relations. Each invocation starts in the preceding invocation's final state. -/
theorem checked_execs (ok : Checked root ll ml hl llProgram mlProgram hlProgram)
    (len : LengthLinked ll ml hl)
    (put : PutLinked ll ml hl) (valid : l.valid = true)
    (cs : List Invocation) (hc : ∀ c ∈ cs, Agreement.Covered c) (s : State) :
    ∃ out, ExactPair (Execs ll l cs s) (Agreement.Execs llProgram l cs s) out ∧
      ExactPair (Execs ml l cs s) (Agreement.Execs mlProgram l cs s) out ∧
      ExactPair (Execs hl l cs s) (Agreement.Execs hlProgram l cs s) out := by
  obtain ⟨_, _, sa, rfl⟩ := checkedImport_spec ok.1
  obtain ⟨_, _, sb, rfl⟩ := checkedImport_spec ok.2.1
  obtain ⟨_, _, sd, rfl⟩ := checkedImport_spec ok.2.2
  obtain ⟨out, same⟩ := Agreement.fixture_execs (linked_emit len put) l cs hc s
  have ea := execs_iff sa valid (.inl len.1) (.inl put.1) cs hc s
  have eb := execs_iff sb valid (.inr (.inl len.2.1)) (.inr (.inl put.2.1)) cs hc s
  have ed := execs_iff sd valid (.inr (.inr len.2.2)) (.inr (.inr put.2.2)) cs hc s
  exact ⟨out, fun r => ⟨(ea r).trans (same r).1, (same r).1⟩,
    fun r => ⟨(eb r).trans (same r).2.1, (same r).2.1⟩,
    fun r => ⟨(ed r).trans (same r).2.2, (same r).2.2⟩⟩

end BnilVarint.Integration
