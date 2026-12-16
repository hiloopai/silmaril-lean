module

public import Silmaril.Dwarf.Frame.Expression.Defs
import Silmaril.Proofs.Dwarf.Frame.Expression

/-! # Exact static admission for scalar CFI expressions -/

public section
namespace Silmaril.Dwarf.Frame.Expression

/-- Every operator boundary of an admitted block has a supported production,
excludes the forbidden set and respects the stack requirements. -/
theorem check_iff (e : Wire.Endian) (w : Width) (depth : Nat) (bs : List UInt8) :
    check e w depth bs = .ok () ↔ Admitted e w depth bs :=
  Silmaril.Proofs.Dwarf.Frame.check_iff e w depth bs

end Silmaril.Dwarf.Frame.Expression
