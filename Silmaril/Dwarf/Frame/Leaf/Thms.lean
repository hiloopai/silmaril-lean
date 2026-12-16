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

/-- The same catalog and executed call work for every byte of the symbol.
Each observation is the projection of a reachable model state. -/
theorem Correct.throughout {σ : Type} {m : Model σ} {src : Eh.Source} {caller : σ}
    {start stop : Nat} (h : Correct m src caller start stop) :
    ∃ n entry frames, m.step caller = some (.call n entry) ∧ m.pc entry = start ∧
      src.Describes frames ∧ ∀ pc, start ≤ pc → pc < stop →
        Recovers m frames (m.site caller n entry) entry pc :=
  Silmaril.Proofs.Dwarf.Frame.Leaf.throughout h

end Silmaril.Dwarf.Frame.Leaf
