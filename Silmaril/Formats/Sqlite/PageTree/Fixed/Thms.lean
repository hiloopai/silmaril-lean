module

public import Silmaril.Formats.Sqlite.File.Observation.Thms
public import Silmaril.Formats.Sqlite.PageTree.Thms

/-!
# Fixed-width terminal normal forms for page-tree stores

These results are separated from the backend view adapters.  They do not define a `File.View.Ops`
instance or a slice adapter.  The carrier is a checked canonical normal-form subtype of the real
`PageTree.Store`: fixed length and equality to `Store.ofList store.toList`.
-/

@[expose] public section

namespace Silmaril.Formats.Sqlite.PageTree

open Silmaril.Formats.Sqlite.File.Observation

namespace Store

/-- Canonical fixed-length page-tree stores: actual `PageTree.Store` values that are already the
backend's `Store.ofList` normal form and whose logical length is fixed. -/
abbrev CanonicalFixed (n : Nat) : Type :=
  { store : Store // store.logicalLen = n ∧ store = Store.ofList store.toList }

namespace CanonicalFixed

/-- Build the canonical store for a fixed byte function, packed by the page-tree backend into
512-byte chunks. -/
def ofFn {n : Nat} (f : Fin n → UInt8) : CanonicalFixed n :=
  let bytes := List.ofFn f
  ⟨Store.ofList bytes, by simp [bytes], by simp [bytes]⟩

/-- Total byte observation at fixed geometry, obtained from the real store lookup. -/
def byte {n : Nat} (store : CanonicalFixed n) (i : Fin n) : UInt8 :=
  (store.1.byte? i.val).getD 0

@[simp] theorem byte_ofFn {n : Nat} (f : Fin n → UInt8) (i : Fin n) :
    byte (ofFn f) i = f i := by
  unfold byte ofFn
  simp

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
  apply List.ext_getElem?
  intro i
  by_cases hi : i < n
  · let idx : Fin n := ⟨i, hi⟩
    have hxsome : x.1.byte? i = some (byte x idx) := by
      unfold byte
      cases hb : x.1.byte? i with
      | none =>
          have hbList : x.1.toList[i]? = none := by
            rw [← Store.byte?_eq_toList x.1 i]
            exact hb
          rw [List.getElem?_eq_none_iff] at hbList
          have hlen := toList_length x
          omega
      | some b => rfl
    have hysome : y.1.byte? i = some (byte y idx) := by
      unfold byte
      cases hb : y.1.byte? i with
      | none =>
          have hbList : y.1.toList[i]? = none := by
            rw [← Store.byte?_eq_toList y.1 i]
            exact hb
          rw [List.getElem?_eq_none_iff] at hbList
          have hlen := toList_length y
          omega
      | some b => rfl
    calc
      x.1.toList[i]? = x.1.byte? i := (Store.byte?_eq_toList x.1 i).symm
      _ = some (byte x idx) := hxsome
      _ = some (byte y idx) := by rw [h idx]
      _ = y.1.byte? i := hysome.symm
      _ = y.1.toList[i]? := Store.byte?_eq_toList y.1 i
  · have hxn : x.1.toList.length ≤ i := by rw [toList_length x]; exact Nat.le_of_not_gt hi
    have hyn : y.1.toList.length ≤ i := by rw [toList_length y]; exact Nat.le_of_not_gt hi
    rw [List.getElem?_eq_none hxn, List.getElem?_eq_none hyn]

end CanonicalFixed

/-- The fixed-geometry category object for canonical page-tree stores of length `n`. -/
def canonicalFixedBytes (n : Nat) : ObservableBytes.FixedBytes n where
  Carrier := CanonicalFixed n
  byte := CanonicalFixed.byte

/-- Canonical fixed page-tree stores are terminal among fixed-width byte implementations. -/
def canonicalFixed_canonical {n : Nat} :
    ObservableBytes.FixedBytes.Canonical (canonicalFixedBytes n) where
  repr := CanonicalFixed.ofFn
  byte_repr := CanonicalFixed.byte_ofFn
  ext := CanonicalFixed.ext

/-- Terminality for checked canonical fixed page-tree store normal forms. -/
theorem canonicalFixed_isTerminal {n : Nat} (A : ObservableBytes.FixedBytes n) :
    ∃! _f : A ⟶ canonicalFixedBytes n, True :=
  ObservableBytes.FixedBytes.canonical_isTerminal canonicalFixed_canonical A

/-- The 512-byte canonical page-tree store normal form is terminal for fixed-width observations. -/
theorem canonicalFixed512_isTerminal (A : ObservableBytes.FixedBytes 512) :
    ∃! _f : A ⟶ canonicalFixedBytes 512, True :=
  canonicalFixed_isTerminal A

/-- The 4 KiB canonical page-tree store normal form is terminal for fixed-width observations. -/
theorem canonicalFixed4096_isTerminal (A : ObservableBytes.FixedBytes 4096) :
    ∃! _f : A ⟶ canonicalFixedBytes 4096, True :=
  canonicalFixed_isTerminal A

end Store

end Silmaril.Formats.Sqlite.PageTree
