module

public import Silmaril.Logic.Lem.Datatype.Adapter.Setup.Defs

/-! # Structural comparison at the boundary between preparation and linking -/

public section
namespace Silmaril.Logic.Lem.Datatype.Adapter

private local instance {n : Nat} {α : Type} [DecidableEq α] : DecidableEq (Fin n → α) :=
  fun f g => decidable_of_iff (∀ i, f i = g i) funext_iff.symm

deriving instance DecidableEq for Header
deriving instance DecidableEq for Field
deriving instance DecidableEq for Layout
deriving instance DecidableEq for Body
deriving instance DecidableEq for Group
deriving instance DecidableEq for Schema

end Silmaril.Logic.Lem.Datatype.Adapter
