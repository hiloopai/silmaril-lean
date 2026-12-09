module

public import Silmaril.Elf.LeafBundle.Dasl.Defs
public import Silmaril.Elf.LeafBundle.Thms

public section

namespace Silmaril.Proofs.Elf.LeafBundle.Dasl

open Silmaril.Elf.LeafBundle Silmaril.Elf.LeafBundle.Dasl

theorem check_runtime (entry : Entry) {kind} {target : Silmaril.Elf.LeafBundle.Dasl.Target kind}
    (checked : entry.check kind target = true) : entry.runtime kind target := by
  cases kind with
  | pure => exact checkBody_runtime (Bool.and_eq_true_iff.mp checked).2
  | buffer =>
    unfold Entry.runtime
    replace checked := (Bool.and_eq_true_iff.mp checked).2
    cases h : entry.row.declaration.signature with
    | registers => simp [h] at checked
    | readBE32 => exact checkBody_runtime (by simpa only [Entry.check, h] using checked)
    | writeBE32 => exact checkBody_runtime (by simpa only [Entry.check, h] using checked)

theorem relates_runtime {artifact entries decl target} :
    Relates artifact entries decl target → Observes artifact entries decl target := by
  unfold Relates Observes
  split
  · exact check_runtime _
  · exact id

end Silmaril.Proofs.Elf.LeafBundle.Dasl
