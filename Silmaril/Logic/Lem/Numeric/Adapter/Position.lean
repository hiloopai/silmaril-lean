module

public import Silmaril.Logic.Lem.Elaboration.Scope.Profiles
public import Silmaril.Logic.Lem.Numeric.Vector.Defs

/-! # Vector positions shared by expression lowering and grouping -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Adapter
open Elaboration (Check)

abbrev ClosedSize (x : Surface.Length) (v : Nat) :=
  ∃ p, Source.LengthOf [] x.val p ∧ p.eval Fin.elim0 = v

def closedSize : (x : Surface.Length) → Check {v // ClosedSize x v}
  | ⟨_, .const c⟩ => .ok ⟨c, .lit c, .lit c, rfl⟩
  | x => do
    let ⟨p, h⟩ ← Source.length [] x
    return ⟨p.eval Fin.elim0, p, h, rfl⟩

def vectorParts {n} : Core.Ty n → Option (Core.Ty n × Nat)
  | .named c ws ts =>
    if h : vectorHead = c then some (ts (h ▸ (0 : Fin 1)), ws (h ▸ (0 : Fin 1))) else none
  | _ => none

end Silmaril.Logic.Lem.Numeric.Adapter
