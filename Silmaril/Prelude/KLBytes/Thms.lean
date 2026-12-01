module

public import Silmaril.Prelude.KLBytes.Defs
import Silmaril.Proofs.Prelude.KLBytes.Basic

@[expose] public section

namespace Silmaril.KLBytes

theorem byteCount_eq (t : KLBytes) : t.byteCount = t.toBytes.toList.length :=
  (KBytes.length_toList t.toBytes t.bytes_wf).symm

@[simp] theorem toBytes_ofBytes (bytes : KBytes) (h : bytes.wf = true) :
    (ofBytes bytes h).toBytes = bytes := rfl

@[simp] theorem toBytes_empty : empty.toBytes = KBytes.empty := rfl

@[simp] theorem byteCount_empty : empty.byteCount = 0 := rfl

@[simp] theorem lfCount_empty : empty.lfCount = 0 := rfl

@[simp] theorem toBytes_append (a b : KLBytes) :
    (a ++ b).toBytes = a.toBytes ++ b.toBytes := rfl

@[simp] theorem byteCount_append (a b : KLBytes) :
    (a ++ b).byteCount = a.byteCount + b.byteCount := rfl

@[simp] theorem lfCount_append (a b : KLBytes) :
    (a ++ b).lfCount = a.lfCount + b.lfCount := rfl

@[simp] theorem byteCount_slice (t : KLBytes) (off width : Nat) (h : off + width ≤ t.byteCount) :
    (t.slice off width h).byteCount = width :=
  KBytes.len_slice t.toBytes off width

theorem toList_slice (t : KLBytes) (off width : Nat) (h : off + width ≤ t.byteCount) :
    (t.slice off width h).toBytes.toList = (t.toBytes.toList.drop off).take width :=
  KBytes.toList_slice t.toBytes off width t.bytes_wf h

/-- A replacement keeps the prefix and suffix of the edited window byte for byte. -/
theorem toList_replace (t : KLBytes) (off width : Nat) (h : off + width ≤ t.byteCount)
    (replacement : KLBytes) :
    (t.replace off width h replacement).toBytes.toList =
      t.toBytes.toList.take off ++ replacement.toBytes.toList ++
        t.toBytes.toList.drop (off + width) := by
  simp only [replace, toBytes_append, KBytes.toList_append, toList_slice, List.drop_zero,
    byteCount_eq]
  rw [← List.length_drop, List.take_length]

@[simp] theorem byteCount_replace (t : KLBytes) (off width : Nat) (h : off + width ≤ t.byteCount)
    (replacement : KLBytes) :
    (t.replace off width h replacement).byteCount = off + replacement.byteCount +
      (t.byteCount - (off + width)) := by
  simp only [replace, byteCount_append, byteCount_slice]

/-- An in-range offset maps to the LF count of the prefix ending there. -/
theorem lineOfOffset?_eq (t : KLBytes) (off : Nat) :
    t.lineOfOffset? off =
      if off ≤ t.byteCount then some ((t.toBytes.toList.take off).count 0x0A) else none :=
  Proofs.Prelude.KLBytes.lineOfOffset?_eq t off

theorem lineStart?_isSome (t : KLBytes) (line : Nat) :
    (t.lineStart? line).isSome ↔ line < t.lineCount :=
  Proofs.Prelude.KLBytes.lineStart?_isSome t line

/-- A line starts at an in-range boundary where its LF count is first attained. -/
theorem lineStart?_eq_some (t : KLBytes) (line off : Nat) :
    t.lineStart? line = some off ↔
      off ≤ t.byteCount ∧ (t.toBytes.toList.take off).count 0x0A = line ∧
        (off = 0 ∨ (t.toBytes.toList.take (off - 1)).count 0x0A < line) :=
  Proofs.Prelude.KLBytes.lineStart?_eq_some t line off

theorem lineOfOffset?_of_lineStart? (t : KLBytes) {line off : Nat}
    (h : t.lineStart? line = some off) : t.lineOfOffset? off = some line := by
  obtain ⟨hOff, hCount, _⟩ := (lineStart?_eq_some t line off).mp h
  rw [lineOfOffset?_eq, ite_eq_left hOff, hCount]

end Silmaril.KLBytes
