module

public import Silmaril.Process.LPS.LoaderMm.Defs
public import Silmaril.Process.LPS.LoaderMm.Memory
import Silmaril.Proofs.Process.LPS.LoaderMm.Conservative
import Silmaril.Proofs.Process.LPS.LoaderMm.Memory

@[expose] public section
set_option autoImplicit false

namespace Silmaril.Process.LPS

theorem mmapLoader_conservative (a n p f d off : Word) (i : SyscallInput) (m : Model)
    (e : SyscallEffect) (m' : Model) (events : List Event)
    (modeled : mmapSpec a n p f d off i m (.ok e m' events)) (o : Outcome SyscallEffect) :
    mmapLoaderSpec a n p f d off i m o ↔ mmapSpec a n p f d off i m o :=
  Silmaril.Proofs.Process.LPS.LoaderMm.mmap_conservative a n p f d off i m e m' events modeled o

theorem mprotectLoader_conservative (a n p : Word) (i : SyscallInput) (m : Model)
    (e : SyscallEffect) (m' : Model) (events : List Event)
    (modeled : mprotectSpec a n p i m (.ok e m' events)) (o : Outcome SyscallEffect) :
    mprotectLoaderSpec a n p i m o ↔ mprotectSpec a n p i m o :=
  Silmaril.Proofs.Process.LPS.LoaderMm.mprotect_conservative a n p i m e m' events modeled o

theorem openatStore_conservative (d a f : Word) (i : SyscallInput) (m : Model)
    (e : SyscallEffect) (m' : Model) (events : List Event)
    (modeled : openatSpec d a f i m (.ok e m' events)) (o : Outcome SyscallEffect) :
    openatStoreSpec d a f i m o ↔ openatSpec d a f i m o :=
  Silmaril.Proofs.Process.LPS.LoaderMm.openat_conservative d a f i m e m' events modeled o

namespace Machines

open Silmaril.Process (Memory Region Permissions Access)

@[simp] theorem applyMemoryEffect_reference (mem : Memory) (eff : SyscallEffect)
    (h : eff.protects = []) : applyMemoryEffect mem eff = applyReferenceMemoryEffect mem eff :=
  by simp [applyReferenceMemoryEffect, applyMemoryEffect, h]

@[simp] theorem protectRange_bytes (mem : Memory) (a n : Nat) (p : Permissions) :
    (protectRange mem a n p).bytes = mem.bytes :=
  Silmaril.Proofs.Process.LPS.LoaderMm.protectRange_bytes mem a n p

theorem subtract_regions_permissions (rs : List Region) (a n addr : Nat) (access : Access) :
    (regionsSubtract rs a (a + n)).any
        (fun s => decide (s.Contains addr) && s.permissions.allows access) =
      (decide (outsideRange a n addr) &&
        rs.any (fun s => decide (s.Contains addr) && s.permissions.allows access)) :=
  Silmaril.Proofs.Process.LPS.LoaderMm.subtract_regions_permissions rs a n addr access

theorem protectRange_permits (mem : Memory) (a n addr : Nat) (p : Permissions) (access : Access) :
    (protectRange mem a n p).permits access addr =
      if a ≤ addr ∧ addr < a + n then p.allows access else mem.permits access addr :=
  Silmaril.Proofs.Process.LPS.LoaderMm.protectRange_permits mem a n addr p access

theorem applyMemoryEffect_frame (mem : Memory) (eff : SyscallEffect) (addr : Nat)
    (frame : MemoryEffectFrame eff addr) : SameMemoryAt mem (applyMemoryEffect mem eff) addr :=
  Silmaril.Proofs.Process.LPS.LoaderMm.applyMemoryEffect_frame mem eff addr frame

end Machines

end Silmaril.Process.LPS
