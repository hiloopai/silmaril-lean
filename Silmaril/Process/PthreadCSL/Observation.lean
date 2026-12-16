module

public import Silmaril.Process.PthreadCSL.Thms
public import Silmaril.Machine.PthreadCSL.Thms

/-! # Comparing primitive results and Sail ownership edges -/

@[expose] public section

namespace Silmaril.Process.PthreadCSL

open Mt.Pthread Machine.PthreadCSL
open Silmaril.X86.MemoryModel.Tso (Mem)

/-- Forget kind and depth. Only the mutex table projects to the SC locks.
The Sail byte heap is external and unchanged. -/
def observe (bytes : Mem) (m : PSt) : Shared Nat Mem Unit :=
  (bytes, ⟨fun k => (m.mtx k).owner, ()⟩)

def spec : Request → Mt.Csl.PrimSpec PSt
  | .trylock => mutexTrylock
  | .lockChecked => mutexLock
  | .unlockChecked => mutexUnlock

def code : Status → Nat
  | .ok => 0
  | .busy => EBUSY
  | .deadlock => EDEADLK
  | .permission => EPERM

end Silmaril.Process.PthreadCSL
