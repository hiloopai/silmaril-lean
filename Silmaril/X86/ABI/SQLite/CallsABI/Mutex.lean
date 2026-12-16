module

public import Silmaril.X86.ABI.SQLite.CallsABI.Thms
public import Silmaril.SSA.SQLite.CallsABI.Nominal.Examples

/-! ABI observation for the embedded mutex in the default SQLite build. -/

public section
namespace Silmaril.SSA.SQLite.CallsABI.X64

open Silmaril.X86.ABI Silmaril.Machine.SystemV.Abi

/-- Under the provider ABI contract, the observed pointer is the address
of the valid first member. The ABI by itself would only recover the bits. -/
theorem observe_mutex {Id : Type} {x : Nominal.Location Id} {live : Id → Option Nominal.Block}
    {block : Nominal.Block} (root : x.within live block Nominal.Examples.sqliteMutexLayout.extent)
    (links : Bindings) {call : Ffi.Call} {final : Ffi.State} {status : BitVec 32}
    {writes : Ffi.Footprint} {apart : Nat → Nat → Prop}
    (resolved : links.foreign? "pthread_mutex_lock" = some call.entry)
    (pre : SysV.Precondition (sysvSig pthreadMutexLock.sig)
      (sysvArgs pthreadMutexLock.sig ((x.pointer block "sqlite3_mutex").bits, ())) call apart)
    (post : SysV.Postcondition (sysvSig pthreadMutexLock.sig)
      (sysvRet pthreadMutexLock.sig status) call final writes) :
    (x.member 0).within live block Nominal.Examples.mutexLayout.extent ∧
      observeSysV? Nominal.Examples.site.erase links call final =
        some ((((x.member 0).pointer block "pthread_mutex_t").bits, ()), status) :=
  ⟨(Nominal.Examples.first_field root).1,
    observe_sysv lockSite links (call := call) (r := status)
      (a := ((x.pointer block "sqlite3_mutex").bits, ())) rfl resolved pre post⟩

end Silmaril.SSA.SQLite.CallsABI.X64
