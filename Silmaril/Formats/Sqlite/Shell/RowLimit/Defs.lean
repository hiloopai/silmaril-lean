module

@[expose] public section
namespace Silmaril.Formats.Sqlite.Shell

/-- Bounds on an already filtered and ordered SELECT result. -/
structure RowLimit where
  count : Option Nat
  offset : Nat

/-- A negative SQL limit has no upper bound. A negative offset skips nothing. -/
def RowLimit.ofInt (count offset : Int) : RowLimit :=
  ⟨if count < 0 then none else some count.toNat, offset.toNat⟩

/-- Skip before taking. Neither bound needs to be added to the other in a
fixed-width register. -/
@[simp] def RowLimit.apply {α : Type} (bounds : RowLimit) (rows : List α) : List α :=
  (rows.drop bounds.offset).take (bounds.count.getD rows.length)

end Silmaril.Formats.Sqlite.Shell
