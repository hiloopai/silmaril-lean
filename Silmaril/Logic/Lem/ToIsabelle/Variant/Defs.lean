module

public import Silmaril.Logic.Lem.Standard.Variant.Defs

/-! # Constructor exports used by the Isabelle/HOL embedding -/

public section
namespace Silmaril.Logic.Lem.ToIsabelle.Variant

export Standard.Variant (Exported declares Unique)

namespace Exported
export Standard.Variant.Exported (mk layout exports)
end Exported

end Silmaril.Logic.Lem.ToIsabelle.Variant
