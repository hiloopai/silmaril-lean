module

public import Silmaril.Logic.Lem.Datatype.Shape.Defs
import Silmaril.Proofs.Logic.Lem.Datatype.Shape

public section
namespace Silmaril.Logic.Lem.Datatype.Shape

/-- Inspecting each member, tag and position reflects equality of entire groups. -/
theorem shape_injective {H : Datatype.Header} : Function.Injective (shape (H := H)) :=
  Proofs.shape_injective

end Silmaril.Logic.Lem.Datatype.Shape
