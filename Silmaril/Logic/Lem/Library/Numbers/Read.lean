module

public import Silmaril.Logic.Lem.Library.Numbers.Thms

/-! # Reading a numerical equation from a closed export -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Numbers.Op
open Core Elaboration
variable {D : TypeModel} {e : Op D}

/-- Resolve a closed export at the given scheme and canonical key.
The proposed value in `e` is not used for lookup or evaluation. -/
def read? {r inputs} (e : Op D) (b : DevelopmentWith r D inputs) :
    Option (@Val 0 D Fin.elim0 e.ty) := do
  let u ← Shallow.value? b e.key e.scheme
  guard (u.key = e.key)
  return u.apply Fin.elim0

theorem realized_of_read {r inputs} {b : DevelopmentWith r D inputs}
    (h : e.read? b = some e.value) : e.Realized b.world.frame := by
  obtain ⟨u, _, hu⟩ := Option.bind_eq_some_iff.mp h
  by_cases hk : u.key = e.key
  · exact (realized_iff u hk).mpr (Option.some.inj (by simpa [hk] using hu))
  · simp [hk] at hu

end Silmaril.Logic.Lem.Library.Numbers.Op
