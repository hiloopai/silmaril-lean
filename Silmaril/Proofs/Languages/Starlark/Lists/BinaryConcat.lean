module

public import Silmaril.Languages.Starlark.Lists.BinaryConcat.Operational.Defs

public section

namespace Silmaril.Proofs.Languages.Starlark.Lists.BinaryConcat

open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Lists.BinaryConcat

private theorem join_eq (state : State) (left right : Array UInt8) :
    join left right state = if left.size + right.size ≤ sequenceSizeLimit then
      .ok (.bytes (left ++ right)) state else .error (.sequenceSizeLimit (left.size + right.size)) state := by
  unfold join checkSequenceSize
  split <;> rfl

theorem joins_iff (state : State) (left right : Array UInt8) (out : Outcome Value) :
    Joins state left right out ↔ join left right state = out := by
  constructor
  · intro ran
    cases ran with
    | @joined payload bound contents =>
      have equal : payload = left ++ right := Array.toList_inj.mp (by simpa only [Array.toList_append] using contents)
      rw [join_eq, ite_eq_left bound, equal]
    | limit exceeded => rw [join_eq, ite_eq_right (Nat.not_le_of_gt exceeded)]
  · rintro rfl
    rw [join_eq]
    split
    · exact .joined ‹_› (Array.toList_append ..)
    · exact .limit (Nat.lt_of_not_ge ‹_›)

end Silmaril.Proofs.Languages.Starlark.Lists.BinaryConcat
