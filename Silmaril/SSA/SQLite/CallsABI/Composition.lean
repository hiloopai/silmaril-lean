module

public import Silmaril.SSA.CallsABI.Composition
public import Silmaril.SSA.SQLite.CallsABI.Defs
import Silmaril.SSA.SQLite.CallsABI.Exports

run_cmd Silmaril.SSA.SQLite.CallsABI.exportModule `Silmaril.SSA.CallsABI.Composition

@[expose] public section
namespace Silmaril.SSA.SQLite.CallsABI

variable {W E : Type}

/-- The default SQLite callback forwards the base address of the first
member and ignores only the helper's integer result. -/
def pthreadMutexEnter (m : Model W E) (p : BitVec 64) : Rel W E Unit :=
  (lockSite.call m (p, ())).bind fun _ => .ret ()

end Silmaril.SSA.SQLite.CallsABI
