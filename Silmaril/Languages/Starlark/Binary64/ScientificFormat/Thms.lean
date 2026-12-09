module

public import Silmaril.Languages.Starlark.Binary64.ScientificFormat.Operational.Defs
import Silmaril.Proofs.Languages.Starlark.Binary64.ScientificFormat

public section

namespace Silmaril.Languages.Starlark.Binary64

theorem scientificNormalizes_iff (magnitude : Nat) (pos : 0 < magnitude) (decade : ScientificDecade) :
    ScientificNormalizes magnitude decade ↔ scientificDecade magnitude pos = decade :=
  Proofs.Languages.Starlark.Binary64.scientificNormalizes_iff magnitude pos decade

theorem scientificRounds_iff (numerator denominator rounded : Nat) (pos : 0 < denominator) :
    ScientificRounds numerator denominator rounded ↔ roundNearestEven numerator denominator = rounded :=
  Proofs.Languages.Starlark.Binary64.scientificRounds_iff numerator denominator rounded pos

theorem scientificDigits_iff (magnitude digits : Nat) (exponent : Int) :
    ScientificDigits magnitude digits exponent ↔ scientificDigits magnitude = (digits, exponent) :=
  Proofs.Languages.Starlark.Binary64.scientificDigits_iff magnitude digits exponent

theorem scientificExponentText_iff (upper : Bool) (exponent : Int) (suffix : String) :
    ScientificExponentText upper exponent suffix ↔ scientificExponentText upper exponent = suffix :=
  Proofs.Languages.Starlark.Binary64.scientificExponentText_iff upper exponent suffix

theorem scientificFloatText_iff (bits : UInt64) (upper : Bool) (text : String) :
    ScientificFloatText bits upper text ↔ scientificFloatText upper bits = text :=
  Proofs.Languages.Starlark.Binary64.scientificFloatText_iff bits upper text

end Silmaril.Languages.Starlark.Binary64
