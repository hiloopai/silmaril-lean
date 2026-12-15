module

public import Silmaril.SSA.SQLite.CallsABI.Thms

/-! Examples of admission and rejection. The one-bit lock below is a test
handler for observable effects. It does not specify POSIX mutexes. -/

@[expose] public section
namespace Silmaril.SSA.SQLite.CallsABI.Tests

def via (address : BitVec 64) : Decl :=
  ⟨.indirect address, .sysv64, ⟨[.ptr], none⟩⟩

theorem indirect_guard :
    Admits [via 0x15590] (via 0x15590) ∧ ¬ Admits [via 0x15590] (via 0x15560) ∧
    ¬ Admits [via 0] (via 0) := by decide +kernel

theorem wrong_interface :
    ¬ Admits [pthreadMutexLock] { pthreadMutexLock with sig := ⟨[.i64], some .i32⟩ } ∧
    ¬ Admits [pthreadMutexLock] { pthreadMutexLock with sig := ⟨[.ptr], none⟩ } ∧
    ¬ Admits [pthreadMutexLock] { pthreadMutexLock with target := .local "pthread_mutex_lock" } ∧
    ¬ Admits [pthreadMutexLock, pthreadMutexLock] pthreadMutexLock := by decide +kernel

theorem unsupported :
    (Decl.mk (.syscall 0) .sysv64 ⟨[], some .i64⟩).supported = false ∧
    (Decl.mk (.syscall (2^30)) .linux64 ⟨[], some .i64⟩).supported = false ∧
    (Decl.mk (.local "spill") .sysv64 ⟨List.replicate 7 .i32, none⟩).supported = false :=
  by decide +kernel

def acquire : Summary pthreadMutexLock.sig Bool (BitVec 64) :=
  fun (args : BitVec 64 × Unit) busy => if args.1 = 0#64 ∨ busy then none else some ([args.1], 0#32, true)

def model : Model Bool (BitVec 64) := fun d =>
  if h : pthreadMutexLock = d then h ▸ Contract.ofSummary acquire
  else Contract.ofSummary fun _ _ => none

theorem acquire_success (p : BitVec 64) (live : p ≠ 0#64) :
    pthreadMutexEnter model p false [p] () true := by
  apply (enter_iff ..).2
  refine ⟨0#32, ?_⟩
  simp [Site.call, lockSite, model, Contract.run, Contract.ofSummary, acquire, live]

theorem acquire_busy (p : BitVec 64) (tr : List (BitVec 64)) (b : Bool) :
    ¬ pthreadMutexEnter model p true tr () b := by
  rw [enter_iff]
  simp [Site.call, lockSite, model, Contract.run, Contract.ofSummary, acquire]

/-- The unused result of an effectful helper does not make the call dead. -/
theorem cannot_erase : pthreadMutexEnter model 1 ≠ Rel.ret () := by
  intro eq
  have h := acquire_success 1 (by decide +kernel)
  exact Bool.noConfusion (eq ▸ h).2.2

end Silmaril.SSA.SQLite.CallsABI.Tests
