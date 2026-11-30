module

public import Silmaril.Semantics.Rust.StackedBorrows.Defs

public section

namespace Silmaril.Proofs.Semantics.Rust.StackedBorrows

open Silmaril.Semantics.Rust.StackedBorrows

theorem writeStack_of_split (tag : Tag) (above below : List Tag) (h : tag ∉ above) :
    writeStack tag (above ++ tag :: below) = some (tag :: below) := by
  induction above with
  | nil => simp [writeStack]
  | cons head tail ih =>
    simp only [List.mem_cons, not_or] at h
    simpa [writeStack, Ne.symm h.1] using ih h.2

theorem writeStack_of_not_mem (tag : Tag) (stack : List Tag) (h : tag ∉ stack) :
    writeStack tag stack = none := by
  induction stack with
  | nil => rfl
  | cons head tail ih =>
    simp only [List.mem_cons, not_or] at h
    simpa [writeStack, Ne.symm h.1] using ih h.2

end Silmaril.Proofs.Semantics.Rust.StackedBorrows
