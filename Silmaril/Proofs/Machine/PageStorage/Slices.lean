module

public import Init.Data.List.TakeDrop
import Init.Omega

/-! Byte-range facts shared by the `Silmaril.Machine.PageStorage` proofs: the quarter reached by
two halvings of a 4096-byte list is the 1024-byte slice of its chunk. -/

@[expose] public section

namespace Silmaril.Proofs.Machine.PageStorage

theorem quarter_slice {α : Type} (L : List α) (hL : L.length = 4096) (q : Fin 4) :
    (if q.val % 2 = 0 then List.take 1024 else List.drop 1024)
        (if q.val < 2 then L.take 2048 else L.drop 2048) =
      (L.drop (1024 * q.val)).take 1024 := by
  match q with
  | ⟨0, _⟩ => simp [List.take_take]
  | ⟨1, _⟩ =>
    show List.drop 1024 (L.take 2048) = (L.drop 1024).take 1024
    rw [List.drop_take]
  | ⟨2, _⟩ => simp
  | ⟨3, _⟩ =>
    simp only [Nat.reduceMod, Nat.one_ne_zero, ↓reduceIte, Nat.reduceMul, Nat.reduceLT,
      List.drop_drop, Nat.reduceAdd]
    rw [List.take_of_length_le (l := L.drop 3072) (by rw [List.length_drop]; omega)]

end Silmaril.Proofs.Machine.PageStorage
