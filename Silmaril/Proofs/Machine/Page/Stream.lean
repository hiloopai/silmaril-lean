module

public import Silmaril.Machine.Page.Stream.Defs
public import Silmaril.Machine.PageStorage.Defs
import Silmaril.Machine.PageStorage.Thms

public section

namespace Silmaril.Proofs.Machine.Page

open Silmaril.Machine.Page
open Silmaril.Machine.PageStorage (toListLE getElem?_toListLE length_toListLE)

theorem toByteStream_get_eq {h : Nat} (p : Page h) (i : Nat) :
    (toByteStream p).get i = (toListLE p).getD i 0 := by
  rw [List.getD_eq_getElem?_getD]
  by_cases hi : i < 2 ^ h
  · simp [toByteStream, hi, Page.readFin, getElem?_toListLE p i hi]
  · have hge : (toListLE p).length ≤ i := by
      simpa [length_toListLE] using Nat.le_of_not_gt hi
    simp [toByteStream, hi, List.getElem?_eq_none hge]

end Silmaril.Proofs.Machine.Page
