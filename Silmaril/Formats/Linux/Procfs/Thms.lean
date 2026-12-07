module

public import Silmaril.Formats.Linux.Procfs.Defs

namespace Silmaril.Formats.Linux.Procfs

theorem table11_complete (k : EntryKind) : k ∈ table11 := by
  cases k <;> simp [table11]

theorem table11_length : table11.length = 19 := by decide

theorem ofName_name (k : EntryKind) : EntryKind.ofName k.name = some k := by
  cases k <;> rfl

theorem name_injective : Function.Injective EntryKind.name := by
  intro a b h
  cases a <;> cases b <;> simp [EntryKind.name] at h ⊢

theorem present_isPresent {α : Type} (value : α) :
    (Availability.present value).isPresent = true := by
  rfl

theorem absent_isNotPresent {α : Type} :
    (Availability.absent : Availability α).isPresent = false := by
  rfl

theorem payload_dispatch (k : EntryKind) (_entry : Entry k) :
    (fun (k : EntryKind) => Payload k) k = Payload k := by
  rfl

theorem path_dispatch_kind (k : EntryKind) (entry : Entry k) :
    Entry.path k entry = "/proc/" ++ toString entry.pid.value ++ "/" ++ k.name := by
  rfl

end Silmaril.Formats.Linux.Procfs
