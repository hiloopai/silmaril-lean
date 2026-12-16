module

public import Silmaril.SSA.SeparationInstitution.Dialects.Languages
public import Silmaril.SSA.SeparationInstitution.ReleaseAcquire.Examples.Thms

/-! # Two SSA exits and a schedule with a detached child -/

@[expose] public section

namespace Silmaril.SSA.SeparationInstitution.Dialects.Examples

open _root_.SSA _root_.SSA.Ref
open MemoryDialects MemoryDialects.Typed ReleaseAcquire.Examples
open scoped ProdAlg
noncomputable section

def lower (r : Rgn Std.sig inputs exits) := regionPool (r.tr.emb T)

def exitTag (γ : I.env inputs) : I.lab (lty exits) :=
  match γ.2 with
  | .inl _ => .inr PUnit.unit
  | .inr _ => .inl (.inr PUnit.unit)

/-- Main retires before the child creates either lock. -/
def detachedLog (j a b : Nat) : List (Event Slot) :=
  [.sync 0 (.fork (j + 1)), .sync 0 (.detach (j + 1)), .sync 0 .finish,
   .sync (j + 1) (.newLock a), .sync (j + 1) (.newLock b),
   .sync (j + 1) (.destroy b), .sync (j + 1) (.destroy a), .sync (j + 1) .finish]

end
end Silmaril.SSA.SeparationInstitution.Dialects.Examples
