module

public import Silmaril.Logic.Lem.Datatype.Adapter.Setup.Defs

/-! # Structural comparison at the boundary between preparation and linking -/

public section
namespace Silmaril.Logic.Lem.Datatype.Adapter

/-- No nominal primitive is opaque to a stored-body comparison. -/
theorem basis_symbolEq_iff (D : Core.TypeModel) (s : Core.Scheme) (x y : (basis D).frag.Const s) :
    ((basis D).symbolEq s x y).isSome ↔ x = y :=
  Core.Fragment.SymbolEq.ofDecidable_iff (F := (basis D).frag) primitiveDecEq s x y

end Silmaril.Logic.Lem.Datatype.Adapter
