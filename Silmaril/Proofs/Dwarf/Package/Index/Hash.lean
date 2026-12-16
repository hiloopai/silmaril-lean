module

public import Silmaril.Dwarf.Package.Index.Defs
import Silmaril.Proofs.Dwarf.Package.Probe

public section
namespace Silmaril.Proofs.Dwarf.Package.Index

open Silmaril.Dwarf Silmaril.Dwarf.Package
variable {a : Package.Index} {sig row : Nat}

theorem lookup (h : a.Hash) :
    probe a.slots sig = some row ↔ 0 < row ∧ a.rows[row - 1]? = some sig := by
  constructor
  · intro hp
    obtain ⟨hn, i, hi⟩ := probe_sound _ _ _ hp
    have hm : Slot.mk sig row ∈ a.slots.toList := by
      apply List.mem_of_getElem?
      simpa using hi
    have he := (h.2.2.1 _ hm).2.2
    exact ⟨Nat.pos_of_ne_zero hn, by simpa [hn] using he⟩
  · rintro ⟨hr, hs⟩
    obtain ⟨hi, he⟩ := Array.getElem?_eq_some_iff.mp hs
    have hp := h.2.2.2 ⟨row - 1, hi⟩
    simpa [he, Nat.sub_add_cancel hr] using hp

theorem absent (h : a.Hash) :
    probe a.slots sig = none ↔ sig ∉ a.rows.toList := by
  constructor
  · intro hn hm
    obtain ⟨i, hi, he⟩ := List.getElem_of_mem hm
    simp only [Array.length_toList, Array.getElem_toList] at hi he
    have hp := h.2.2.2 ⟨i, hi⟩
    simp [he, hn] at hp
  · intro hnot
    cases hp : probe a.slots sig with
    | none => rfl
    | some r =>
      have hr := ((lookup h).mp hp).2
      exact (hnot (List.mem_of_getElem? (by simpa using hr))).elim

theorem decoded {k : Kind} {e : Wire.Endian} {data : ByteArray}
    (h : Package.Index.decode k e data = .ok a) : a.Encoded k e data := by
  unfold Package.Index.decode at h
  split at h
  · contradiction
  split at h
  · cases Except.ok.inj h; assumption
  · contradiction

end Silmaril.Proofs.Dwarf.Package.Index
