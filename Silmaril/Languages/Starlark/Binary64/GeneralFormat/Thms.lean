module

public import Silmaril.Languages.Starlark.Binary64.GeneralFormat.Operational.Defs
import Silmaril.Proofs.Languages.Starlark.Binary64.GeneralFormat

public section

namespace Silmaril.Languages.Starlark.Binary64

theorem generalLayouts_iff (upper : Bool) (digits : List Char) (point : Int) (text : String)
    (nonempty : digits ≠ []) : GeneralLayouts upper digits point text ↔ generalLayout upper digits point = text :=
  Proofs.Languages.Starlark.Binary64.generalLayouts_iff upper digits point text nonempty

/-- Exact spelling agreement for every binary64 encoding, separately from
the shortest-decimal selection proof. -/
theorem generalFloatText_iff (bits : UInt64) (upper : Bool) (text : String) :
    GeneralFloatText bits upper text ↔ generalFloatText upper bits = text :=
  Proofs.Languages.Starlark.Binary64.generalFloatText_iff bits upper text

end Silmaril.Languages.Starlark.Binary64
