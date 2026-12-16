module

public import Silmaril.Dwarf.Frame.Leaf.Defs
public import Silmaril.Dwarf.Frame.Range.Thms
import Silmaril.Proofs.Dwarf.Frame.Leaf

/-! # From an executed model call to complete unwind coverage -/

public section
namespace Silmaril.Dwarf.Frame.Leaf

/-- Includes the call, each step, the restored state after return and
unwind correctness at every address. Relative to the supplied model. -/
theorem validate_sound {σ : Type} {m : Model σ} {src : Eh.Source}
    {caller : σ} {start stop fuel : Nat} (h : validate m src caller start stop fuel = .ok ()) :
    Correct m src caller start stop :=
  Silmaril.Proofs.Dwarf.Frame.Leaf.sound h

end Silmaril.Dwarf.Frame.Leaf
