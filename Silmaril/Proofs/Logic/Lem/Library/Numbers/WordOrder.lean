module

public import Silmaril.Logic.Lem.Library.Numbers.WordOrder.Defs
import all Silmaril.Logic.Lem.Library.Numbers.WordOrder.Defs
import all Silmaril.Logic.Lem.Shallow.Notation
import all Init.Data.String.Defs
import all Init.Data.Repr
import all Silmaril.Logic.Lem.Classes.Adapter.Defs

/-! # Reading the word comparisons and magnitude test in the original exports -/

namespace Silmaril.Logic.Lem.Library.Numbers.WordOrder.Proofs
open scoped Shallow

private def magnitude {w} (x : BitVec w) := if decide (0 ≤ x.toInt) then x else -x

private theorem magnitude_eq (w) : @magnitude w = BitVec.abs := funext Conversions.abs_eq

private theorem code32 (p : Profile) :
    (read32 p gt32, read32 p ge32, read32 p abs32) =
      (some gt32.value, some ge32.value, some (@magnitude 32)) := by
  cases p <;> lem_rfl

private theorem code64 (p : Profile) :
    (read64 p gt64, read64 p ge64, read64 p abs64) =
      (some gt64.value, some ge64.value, some (@magnitude 64)) := by
  cases p <;> lem_rfl

attribute [local irreducible] linked32 linked64

public theorem equations32 (p : Profile) :
    read32 p gt32 = some gt32.value ∧ read32 p ge32 = some ge32.value ∧
      read32 p abs32 = some abs32.value := by
  have h := code32 p
  rw [magnitude_eq] at h
  obtain ⟨a, bc⟩ := Prod.mk.inj h
  exact ⟨a, Prod.mk.inj bc⟩

public theorem equations64 (p : Profile) :
    read64 p gt64 = some gt64.value ∧ read64 p ge64 = some ge64.value ∧
      read64 p abs64 = some abs64.value := by
  have h := code64 p
  rw [magnitude_eq] at h
  obtain ⟨a, bc⟩ := Prod.mk.inj h
  exact ⟨a, Prod.mk.inj bc⟩

private theorem realized {r inputs} (v : Elaboration.Check (Elaboration.DevelopmentWith r D inputs))
    (a b c : Op D)
    (h : v.toOption.bind a.read? = some a.value ∧ v.toOption.bind b.read? = some b.value ∧
      v.toOption.bind c.read? = some c.value) :
    ∃ d, v = .ok d ∧ a.Realized d.world.frame ∧ b.Realized d.world.frame ∧ c.Realized d.world.frame := by
  cases v with
  | error _ => cases h.1
  | ok d => exact ⟨d, rfl, Op.realized_of_read h.1, Op.realized_of_read h.2.1, Op.realized_of_read h.2.2⟩

public theorem realized32 (p : Profile) :
    ∃ d, linked32 p = .ok d ∧ gt32.Realized d.world.frame ∧
      ge32.Realized d.world.frame ∧ abs32.Realized d.world.frame :=
  realized _ _ _ _ (equations32 p)

public theorem realized64 (p : Profile) :
    ∃ d, linked64 p = .ok d ∧ gt64.Realized d.world.frame ∧
      ge64.Realized d.world.frame ∧ abs64.Realized d.world.frame :=
  realized _ _ _ _ (equations64 p)

end Silmaril.Logic.Lem.Library.Numbers.WordOrder.Proofs
