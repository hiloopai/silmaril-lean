module

public import Silmaril.Languages.Starlark.Binary64.DecimalFormat.Operational.Defs
import Silmaril.Proofs.Languages.Starlark.Binary64.DecimalFormat

public section

namespace Silmaril.Languages.Starlark.Binary64

theorem decimalRounds_iff (magnitude rounded : Nat) :
    DecimalRounds magnitude rounded ↔ decimalRound magnitude = rounded :=
  Proofs.Languages.Starlark.Binary64.decimalRounds_iff magnitude rounded

theorem decimalFloatText_iff (bits : UInt64) (upper : Bool) (text : String) :
    DecimalFloatText bits upper text ↔ decimalFloatText upper bits = text :=
  Proofs.Languages.Starlark.Binary64.decimalFloatText_iff bits upper text

end Silmaril.Languages.Starlark.Binary64
