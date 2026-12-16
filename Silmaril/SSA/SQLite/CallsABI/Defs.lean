module

public import Silmaril.SSA.CallsABI.Defs
import Silmaril.SSA.SQLite.CallsABI.Exports

run_cmd Silmaril.SSA.SQLite.CallsABI.exportModule `Silmaril.SSA.CallsABI.Defs

@[expose] public section
namespace Silmaril.SSA.SQLite.CallsABI

/-- The default non-debug SQLite pthread entry discards this int result. -/
def pthreadMutexLock : Decl :=
  ⟨.foreign "pthread_mutex_lock", .sysv64, ⟨[.ptr], some .i32⟩⟩

def lockSite : Site [pthreadMutexLock] := ⟨pthreadMutexLock, by decide +kernel⟩

end Silmaril.SSA.SQLite.CallsABI
