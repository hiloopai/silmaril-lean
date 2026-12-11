module

public import Silmaril.Logic.Lem.Recursion.Spine.Environment.Defs
import Silmaril.Proofs.Logic.Lem.Recursion.Spine.Environment

/-! # Type-variable counts and cutoff shifts in the linked environment -/

public section
namespace Silmaril.Logic.Lem.Recursion.Spine.Environment
variable (isa : Bool) (m n : Nat) (x : Binding isa) (xs : List (Binding isa))

theorem linked : Standard.linkSources (target isa) sources = .ok (project isa) := input.standard_ok _

/-- The first cons row recognizes precisely the exported nullary constructor. -/
theorem recognized : tag isa x = true ↔ x = tv isa :=
  Proofs.recognized ..

theorem count_value : count isa xs = xs.countP (tag isa) :=
  Proofs.count_value ..

theorem shift_nil : shift isa m n [] = [] :=
  Proofs.shift_nil ..

theorem shift_cons :
    shift isa m n (x :: xs) = move isa (m + xs.countP (tag isa)) n x :: shift isa m n xs :=
  Proofs.shift_cons ..

/-- The bindings to the left and the current binding contribute nothing
to the cutoff. The suffix is counted before any binding is shifted. -/
theorem shift_at (pre : List (Binding isa)) :
    (shift isa m n (pre ++ x :: xs))[pre.length]? = some (move isa (m + xs.countP (tag isa)) n x) :=
  Proofs.shift_at ..

theorem shift_length : (shift isa m n xs).length = xs.length := by
  induction xs with
  | nil => rw [shift_nil]
  | cons z zs ih => simp only [shift_cons, List.length_cons, ih]

end Silmaril.Logic.Lem.Recursion.Spine.Environment
