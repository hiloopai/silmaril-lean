module

public import Silmaril.Formats.Sqlite.File.Header.Raw.Defs

public section
open Silmaril.Formats.Sqlite.File Silmaril.Formats.Sqlite.File.Header
namespace Silmaril.Proofs.Formats.Sqlite.File.Header.Raw

universe u

private theorem readBE?_list {V : Type u} [View.Ops V] (v : V) (off : Nat) (xs : List UInt8)
    (bytes : ∀ i < xs.length, View.byte? v (off + i) = xs[i]?) :
    View.readBE? v off xs.length = some (KBytes.leVal xs.reverse) := by
  generalize eq : xs.reverse = rev
  have orig : xs = rev.reverse := by rw [← eq, List.reverse_reverse]
  subst xs
  clear eq
  induction rev with
  | nil => simp [View.readBE?, KBytes.leVal]
  | cons x xs ih =>
    simp only [List.reverse_cons] at bytes ⊢
    have prev := ih (by
      intro i hi
      rw [← List.getElem?_append_left (l₂ := [x]) hi]
      exact bytes i (by simp only [List.length_append, List.length_singleton]; omega))
    have last := bytes xs.reverse.length (by simp)
    simp at last
    unfold View.readBE? at prev ⊢
    simp at prev
    simp [List.range_succ, List.foldlM_append, prev, last, KBytes.leVal, Nat.mul_comm, Nat.add_comm]

theorem observed_field {V : Type u} [View.Ops V] {v : V} {h : Raw}
    (seen : Raw.Observed v h) (f : Raw.Field) :
    View.readBE? v f.offset f.width = some (h.value f) := by
  have bytes (i : Nat) (hi : i < (h.slot f).toList.length) :
      View.byte? v (f.offset + i) = (h.slot f).toList[i]? := by
    have lt : i < f.width := by simpa using hi
    have bound : f.offset + i < 100 := by have := f.fits; omega
    rw [seen.2 _ bound]
    have size : h.encode.size = 100 := h.size
    simp [Raw.slot, size, bound, lt]
  simpa [Raw.value] using readBE?_list v f.offset (h.slot f).toList bytes

end Silmaril.Proofs.Formats.Sqlite.File.Header.Raw
