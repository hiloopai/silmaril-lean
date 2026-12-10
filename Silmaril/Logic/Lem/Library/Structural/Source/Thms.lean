module

public import Silmaril.Logic.Lem.Library.Structural.Source.Defs
import all Silmaril.Logic.Lem.Datatype.Thms
import all Silmaril.Logic.Lem.Datatype.Adapter.Coverage.Thms
import all Silmaril.Logic.Lem.Shallow.Notation
import all Silmaril.Logic.Lem.Datatype.Source.Check
import all Silmaril.Logic.Lem.Datatype.Source.Types.Check
import all Silmaril.Logic.Lem.Datatype.Adapter.Setup.Compare
import all Silmaril.Logic.Lem.Datatype.Adapter.Defs
import all Silmaril.Logic.Lem.Datatype.Adapter.Coverage.Resolver
import all Silmaril.Logic.Lem.Datatype.Adapter.Expression.Constructor
import all Silmaril.Logic.Lem.Pattern.Resolver.Defs
import Silmaril.Proofs.Logic.Lem.Library.Structural.Source.Shape

/-! # Kernel replay of finite layouts in a nominal source link -/

public section
namespace Silmaril.Logic.Lem.Library.Structural.Source

/-- Inspecting each member, tag and position reflects equality of entire groups. -/
theorem shape_injective {H : Datatype.Header} : Function.Injective (shape (H := H)) :=
  Proofs.shape_injective

end Silmaril.Logic.Lem.Library.Structural.Source
