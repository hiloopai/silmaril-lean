module

public import Silmaril.Formats.FileSpan.Defs
import Silmaril.Proofs.Formats.FileSpan.Bounds

public section

namespace Silmaril.Formats.FileSpan

open Silmaril.Proofs.Formats.FileSpan

universe u

-- Theorems that do not need DecidableEq come first to avoid the
-- "automatically included unused instance" warning under --wfail.
variable {FileId : Type u}

theorem overlaps_comm {a b : FileSpan FileId} :
    a.Overlaps b ↔ b.Overlaps a :=
  Silmaril.Proofs.Formats.FileSpan.overlaps_comm

theorem within_refl (a : FileSpan FileId) : a.Within a :=
  Silmaril.Proofs.Formats.FileSpan.within_refl a

theorem within_trans {a b c : FileSpan FileId}
    (hab : a.Within b) (hbc : b.Within c) : a.Within c :=
  Silmaril.Proofs.Formats.FileSpan.within_trans hab hbc

@[simp] theorem empty_length (file : FileId) (pos : Nat) :
    (FileSpan.empty file pos).span.length = 0 := rfl

@[simp] theorem empty_stop (file : FileId) (pos : Nat) :
    (FileSpan.empty file pos).span.stop = pos := by
  simp [Span.Absolute.stop, FileSpan.empty]

theorem empty_not_overlaps (file : FileId) (pos : Nat) (b : FileSpan FileId) :
    ¬ (FileSpan.empty file pos).Overlaps b :=
  Silmaril.Proofs.Formats.FileSpan.empty_not_overlaps file pos b

theorem adjacent_not_overlaps {a b : FileSpan FileId}
    (hadj : a.Adjacent b) : ¬ a.Overlaps b :=
  Silmaril.Proofs.Formats.FileSpan.adjacent_not_overlaps hadj

-- Hull theorems need DecidableEq.
variable [DecidableEq FileId]

theorem hull_nil_eq : hull ([] : List (FileSpan FileId)) = none :=
  Silmaril.Proofs.Formats.FileSpan.hull_nil

theorem hull_singleton_eq (s : FileSpan FileId) :
    hull [s] = some ⟨s.file, ⟨s.span.start, s.span.stop - s.span.start⟩⟩ :=
  Silmaril.Proofs.Formats.FileSpan.hull_singleton s

end Silmaril.Formats.FileSpan
