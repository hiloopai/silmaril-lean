module

public import Silmaril.Dwarf.Macros.Defs

public section
namespace Silmaril.Proofs.Dwarf.Macros
open Silmaril.Dwarf.Macros

theorem balanced_iff (depth : Nat) (evs : List Event) :
    balanced depth evs = true ↔ Nested depth evs := by
  constructor
  · induction evs generalizing depth with
    | nil => simp only [balanced, beq_iff_eq]; rintro rfl; exact .done
    | cons ev evs ih =>
      cases ev with
      | define _ _ => exact fun h => .define (ih _ h)
      | undefine _ _ => exact fun h => .undefine (ih _ h)
      | enter _ _ => exact fun h => .enter (ih _ h)
      | leave =>
        cases depth with
        | zero => simp [balanced]
        | succ _ => exact fun h => .leave (ih _ h)
  · intro h
    induction h <;> simp_all [balanced]

theorem validate_iff (actual expected : List Event) :
    validate actual expected = true ↔ Nested 0 actual ∧ actual = expected := by
  simp [validate, balanced_iff]

end Silmaril.Proofs.Dwarf.Macros
end
