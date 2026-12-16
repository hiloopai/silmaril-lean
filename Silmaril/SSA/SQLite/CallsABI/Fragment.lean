module

public import Silmaril.SSA.CallsABI.Fragment
public import Silmaril.SSA.SQLite.CallsABI.Composition
import Silmaril.SSA.SQLite.CallsABI.Exports

run_cmd Silmaril.SSA.SQLite.CallsABI.exportModule `Silmaril.SSA.CallsABI.Fragment

@[expose] public section
namespace Silmaril.SSA.SQLite.CallsABI

/-- One pointer, one foreign call, one discarded status. -/
def enterTerm : _root_.SSA.Tm (iterSig [pthreadMutexLock]) .imp [.base .ptr] .unit :=
  .let_ (lockSite.app (.pair (.var .z) .unit)) .unit

end Silmaril.SSA.SQLite.CallsABI
