module

public import Silmaril.Machine.CalendarRecord.Defs

@[expose] public section

namespace Silmaril.Machine.CalendarRecord.Proofs

theorem noAssignment_excludes {p : Profile} {S : Signature p} {Label : Type*}
    (M : Model S Label) (source : Source) (day : S.Observation) (label : Label)
    (h : M.Holds ⟨⟨day, .noAssignment⟩, source⟩) :
    ¬ M.Holds ⟨⟨day, .assignment label⟩, source⟩ := by
  change (Finding.noAssignment : Finding Label).RecordedBy (M source day) at h
  change ¬ (Finding.assignment label).RecordedBy (M source day)
  generalize M source day = record at h ⊢
  cases record with
  | none => exact False.elim h
  | some labels =>
    change labels = [] at h
    subst labels
    exact List.not_mem_nil

end Silmaril.Machine.CalendarRecord.Proofs
