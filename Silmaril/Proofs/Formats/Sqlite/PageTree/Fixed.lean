module

public import Silmaril.Formats.Sqlite.PageTree.Fixed.Defs

/-! Extensionality of the canonical fixed-length store. -/

public section

namespace Silmaril.Proofs.Formats.Sqlite.PageTree.Fixed

open Silmaril.Formats.Sqlite.PageTree
open Store Store.CanonicalFixed

private theorem toList_length {n : Nat} (store : CanonicalFixed n) : store.1.toList.length = n := by
  unfold Store.toList
  have h := Silmaril.KBytes.length_toList store.1.bytes store.1.wf
  rw [store.1.len_eq, store.2.1] at h
  exact h

/-- Canonical fixed stores are extensionally equal when their fixed byte observations agree. -/
theorem ext {n : Nat} (x y : CanonicalFixed n)
    (h : ∀ i, byte x i = byte y i) : x = y := by
  apply Subtype.ext
  rw [x.2.2, y.2.2]
  congr 1
  apply List.ext_getElem ((toList_length x).trans (toList_length y).symm)
  intro i hx hy
  have hi : i < n := by simpa [toList_length] using hx
  simpa only [byte, Store.byte?_eq_toList, List.getElem?_eq_getElem hx,
    List.getElem?_eq_getElem hy, Option.getD_some] using h ⟨i, hi⟩

end Silmaril.Proofs.Formats.Sqlite.PageTree.Fixed
