module

public import Silmaril.Formats.Sqlite.File.Observation.Thms
public import Silmaril.Prelude.Pages.Read.Thms

public section
namespace Silmaril.Proofs.Formats.Sqlite.File.PageRead.Observation

open Silmaril.Formats.Sqlite.File.Observation Silmaril.PageRead

universe u
variable (A : ObservableBytes.{u})

theorem readExact?_eq_slice (x : A.Carrier) (off n : Nat) :
    readExact? (A.byte? x) off n =
      if n = 0 then some [] else A.readSlice? x off n := by
  by_cases hz : n = 0
  · simp [hz, readExact?]
  rw [ite_eq_right hz]
  by_cases hb : off + n ≤ A.logicalLen x
  · rw [ObservableBytes.readSlice?_eq_some_of_le x hb, readExact?_eq_some_iff]
    refine ⟨by simp, fun i hi => ?_⟩
    obtain ⟨b, h⟩ := A.byte?_in x (off + i) (by omega)
    change A.byte? x (off + i) = _
    simp [hi, h]
  · rw [ObservableBytes.readSlice?_eq_none_of_not_le x hb, ← Option.not_isSome_iff_eq_none,
        readExact?_isSome_iff]
    intro hall
    have h := hall (n - 1) (by omega)
    change (A.byte? x (off + (n - 1))).isSome at h
    rw [A.byte?_out _ _ (by omega)] at h
    contradiction

theorem obsEq_iff_pageRead_one (x y : A.Carrier) :
    A.ObsEq x y ↔ PageRead.Equiv (ofReader 1 (A.byte? x)) (ofReader 1 (A.byte? y)) := by
  rw [ofReader_one_iff]
  constructor
  · exact fun h => funext h.2
  · intro eq
    have same : A.snapshotList x = A.snapshotList y := List.ext_getElem? fun i => by
      rw [A.snapshotList_get?, A.snapshotList_get?, eq]
    exact ⟨by rw [← A.snapshotList_length x, same, A.snapshotList_length], congrFun eq⟩

end Silmaril.Proofs.Formats.Sqlite.File.PageRead.Observation
