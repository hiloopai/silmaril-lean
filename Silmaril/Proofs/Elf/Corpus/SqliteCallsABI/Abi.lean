module

public import Silmaril.Elf.Corpus.SqliteCallsABI.Defs
import Silmaril.Proofs.Elf.Corpus.SqliteCallsABI.Jumps

public section
namespace Silmaril.Proofs.Elf.Corpus.SqliteCallsABI

open Silmaril.Elf.Corpus.SqliteCallsABI
open Silmaril.SSA.SQLite.CallsABI Silmaril.SSA.SQLite.CallsABI.X64
open Silmaril.X86 (Word)
open Silmaril.X86.Ext.Wire (Platform step)
open Silmaril.Elf.Corpus.SqliteMutex.Unlock (atRip)
open Silmaril.X86.ABI Silmaril.Machine.SystemV.Abi

private def enterPlan (base : Nat) := SysV.planObjects .void base false [.pointer] []
private def lockPlan (base : Nat) :=
  SysV.planObjects (.direct [⟨0, 4, .gp .rax⟩]) base false [.pointer] []

private theorem plan_enter (call : Ffi.Call) :
    (sysvSig enterSig).atCall call = .ok (enterPlan (SysV.entrySP call + 8)) := by
  rfl

private theorem plan_lock (call : Ffi.Call) :
    (sysvSig pthreadMutexLock.sig).atCall call = .ok (lockPlan (SysV.entrySP call + 8)) := by
  rfl

theorem forward_entry {call : Ffi.Call} {apart : Nat → Nat → Prop}
    (p target : Word)
    (pre : SysV.Precondition (sysvSig enterSig) (sysvArgs enterSig (p, ())) call apart) :
    SysV.Precondition (sysvSig pthreadMutexLock.sig) (sysvArgs pthreadMutexLock.sig (p, ()))
      (tailCall call target) apart := by
  obtain ⟨pl, ok⟩ := pre
  have plan := ok.planned
  rw [plan_enter] at plan
  cases Except.ok.inj plan
  refine ⟨_, plan_lock _, rfl, ?_, ok.extras, ok.alignment, ok.noWrap, ok.link, ok.sret,
    ok.fs, ok.direction, ok.x87Mode, ok.al⟩
  exact ok.named

theorem forward_return {call : Ffi.Call} {final : Ffi.State} {writes : Ffi.Footprint}
    (target : Word) (status : BitVec 32)
    (post : SysV.Postcondition (sysvSig pthreadMutexLock.sig)
      (sysvRet pthreadMutexLock.sig status) (tailCall call target) final writes) :
    SysV.Postcondition (sysvSig enterSig) (sysvRet enterSig ()) call final writes := by
  obtain ⟨pl, planned, ret, fs, _, frame⟩ := post
  rw [plan_lock] at planned
  cases Except.ok.inj planned
  refine ⟨_, plan_enter _, ?_, fs, rfl, frame⟩
  exact ⟨ret.pc, ret.stack, ret.calleeSaved, ret.direction, ret.x87Mode, ret.mxcsrControl,
    ret.x87Control, ret.threadPointer⟩

theorem checked_return {W E : Type} [DecidableEq W] [DecidableEq E]
    (m : Model W E) (f : Summary pthreadMutexLock.sig W E)
    (exactSummary : m pthreadMutexLock = Contract.ofSummary f)
    (links : Bindings) {p target : Word} {call : Ffi.Call} {final : Ffi.State}
    {status : BitVec 32} {writes : Ffi.Footprint} {apart : Nat → Nat → Prop}
    {tr : List E} {w w' : W}
    (resolved : links.foreign? "pthread_mutex_lock" = some target)
    (pre : SysV.Precondition (sysvSig enterSig) (sysvArgs enterSig (p, ())) call apart)
    (post : SysV.Postcondition (sysvSig pthreadMutexLock.sig)
      (sysvRet pthreadMutexLock.sig status) (tailCall call target) final writes)
    (checked : agrees pthreadMutexLock.sig f (p, ()) w tr w'
      (observeSysV? lockSite links (tailCall call target) final)) :
    lockSite.call m (p, ()) w tr status w' ∧ pthreadMutexEnter m p w tr () w' ∧
      SysV.Postcondition (sysvSig enterSig) (sysvRet enterSig ()) call final writes := by
  have seen := observe_sysv lockSite links (call := tailCall call target)
    (a := (p, ())) (r := status) rfl resolved (forward_entry p target pre) post
  obtain ⟨r, hr, result⟩ := (agrees_iff ..).1 checked
  have same : status = r := (Prod.mk.inj (Option.some.inj (seen.symm.trans hr))).2
  have handler : lockSite.call m (p, ()) w tr status w' := by
    change (m pthreadMutexLock).run (p, ()) w tr status w'
    rw [exactSummary, same]
    exact result
  exact ⟨handler, (enter_iff ..).2 ⟨status, handler⟩, forward_return target status post⟩

theorem at_helper {platform : Platform} {bias target p : Word} {call : Ffi.Call}
    {apart : Nat → Nat → Prop}
    (pc : call.entry = bias + enterAddress)
    (loaded : Loaded bias target call.initial.machine)
    (pre : SysV.Precondition (sysvSig enterSig) (sysvArgs enterSig (p, ())) call apart) :
    let mid := atRip call.initial.machine (bias + pltAddress)
    step platform call.exit call.initial.machine = .retired mid ∧
    step platform call.exit mid = .retired (tailCall call target).initial.machine ∧
    SysV.Precondition (sysvSig pthreadMutexLock.sig) (sysvArgs pthreadMutexLock.sig (p, ()))
      (tailCall call target) apart := by
  let mid := atRip call.initial.machine (bias + pltAddress)
  obtain ⟨pl, entry⟩ := pre
  refine ⟨to_plt (entry.pc.trans pc) loaded.enter, ?_, forward_entry p target ⟨pl, entry⟩⟩
  have jump := @to_target platform call.exit bias target mid rfl
    (by simpa only [mid, atRip] using loaded.plt)
    (by simpa only [mid, atRip] using loaded.slot)
  simpa only [tailCall, mid, atRip] using jump

end Silmaril.Proofs.Elf.Corpus.SqliteCallsABI
