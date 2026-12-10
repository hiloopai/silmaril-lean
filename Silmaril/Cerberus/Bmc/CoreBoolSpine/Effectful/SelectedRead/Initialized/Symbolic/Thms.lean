module

public import Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Initialized.Symbolic.Defs
import Silmaril.Proofs.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Initialized.Symbolic.Query

public section
namespace Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Initialized.Symbolic

open Silmaril.Logic.Smt

variable (p : Profile Unit) (b : Bool)

/-- The scoped generator and span checks emit this script for every profile. -/
theorem emits : compile p b = some (query p b) := Proofs.emits p b

theorem wellFormed : (query p b).wellFormed = true := Proofs.wellFormed p b

theorem wellSorted : (query p b).wellSorted = true := Proofs.wellSorted p b

/-- Same interpretation on both sides, including all selectors, clocks and the
pinned tag. The candidate in the older query is now read from the model. -/
theorem holds_iff (ρ : Model) :
    (query p b).Holds ρ ↔ ∃ z, ρ readName = .int z ∧ p.atInput z b ρ :=
  Proofs.holds_iff p b ρ

/-- Every integer is possible off path. The active read must match the
signed initializer, which already lies in the profile's inclusive bounds. -/
theorem sat_value_iff (z : Int) :
    (∃ ρ, (query p b).Holds ρ ∧ ρ readName = .int z) ↔
      (b = true → z = p.input.specifiedInteger) :=
  Proofs.sat_value_iff p b z

theorem sat : (query p b).Sat := by
  obtain ⟨ρ, h, _⟩ := (sat_value_iff p b p.input.specifiedInteger).mpr (fun _ => rfl)
  exact ⟨ρ, h⟩

end Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Initialized.Symbolic
