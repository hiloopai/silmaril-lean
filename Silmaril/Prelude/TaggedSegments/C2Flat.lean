module

public import Silmaril.Prelude.TaggedSegments.C2

@[expose] public section

namespace Silmaril.TaggedSegments

abbrev Sized (n : Nat) := {bs : List UInt8 // bs.length = n}

def sizedAppendEquiv (m k : Nat) : Sized m × Sized k ≃ Sized (m + k) where
  toFun pair := ⟨pair.1.1 ++ pair.2.1, by
    rw [List.length_append, pair.1.2, pair.2.2]⟩
  invFun bytes :=
    (⟨bytes.1.take m, by
        rw [List.length_take, bytes.2]
        simp⟩,
      ⟨bytes.1.drop m, by
        rw [List.length_drop, bytes.2]
        omega⟩)
  left_inv pair := by
    apply Prod.ext
    · apply Subtype.ext
      exact List.take_left' pair.1.2
    · apply Subtype.ext
      exact List.drop_left' pair.1.2
  right_inv bytes := by
    apply Subtype.ext
    simp

end Silmaril.TaggedSegments
