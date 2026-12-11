module

public import Silmaril.Formats.Sqlite.File.Observation.Thms
public import Silmaril.Formats.Sqlite.File.PageRead.Thms
import Silmaril.Proofs.Formats.Sqlite.File.PageRead.Observation

/-! # Full pages of existing finite byte observations

Use the existing `ObservableBytes.byte?` directly. No carrier instance is
needed, even if the same carrier supports several distinct observations.
Bounded slices and exact reads differ only for empty requests past the end.
-/

public section
namespace Silmaril.Formats.Sqlite.File.Observation.ObservableBytes

open Silmaril.PageRead
universe u
variable (A : ObservableBytes.{u})

theorem readExact?_eq_slice (x : A.Carrier) (off n : Nat) :
    readExact? (A.byte? x) off n =
      if n = 0 then some [] else A.readSlice? x off n :=
  Silmaril.Proofs.Formats.Sqlite.File.PageRead.Observation.readExact?_eq_slice A x off n

theorem obsEq_iff_pageRead_one (x y : A.Carrier) :
    A.ObsEq x y ↔ PageRead.Equiv (ofReader 1 (A.byte? x)) (ofReader 1 (A.byte? y)) :=
  Silmaril.Proofs.Formats.Sqlite.File.PageRead.Observation.obsEq_iff_pageRead_one A x y

theorem ofReader_eq_readSlice? (x : A.Carrier) (size number : Nat) :
    ofReader size (A.byte? x) number =
      if size = 0 ∨ number = 0 then none else A.readSlice? x ((number - 1) * size) size := by
  by_cases hs : size = 0 <;> simp [ofReader, hs, readExact?_eq_slice]

theorem pageRead_snapshot (x : A.Carrier) (size : Nat) :
    PageRead.Equiv (ofReader size (A.byte? x)) (ofList size (A.snapshotList x)) :=
  fun p => congrArg (fun f => ofReader size f p) (funext (A.snapshotList_get? x)).symm

theorem pageRead_hasCount (x : A.Carrier) {size : Nat} (hs : 0 < size) :
    HasCount (ofReader size (A.byte? x)) (A.logicalLen x / size) := by
  rw [funext (pageRead_snapshot A x size), ← A.snapshotList_length x]
  exact dense_hasCount (dense_list (A.snapshotList x)) hs

theorem Hom.pageRead_equiv {A B : ObservableBytes.{u}} (f : Hom A B)
    (x : A.Carrier) (size : Nat) :
    PageRead.Equiv (ofReader size (B.byte? (f.map x))) (ofReader size (A.byte? x)) :=
  fun p => congrArg (fun g => ofReader size g p) (funext (f.byte_eq x))

end Silmaril.Formats.Sqlite.File.Observation.ObservableBytes
