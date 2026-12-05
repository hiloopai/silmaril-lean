module

public import Silmaril.Elf.Link.Storeld.SysLoader.Thms
import Silmaril.Proofs.Elf.Link.Storeld.SysLoader.Grants
import Silmaril.Proofs.Elf.Link.Storeld.SysLoader.Replay
import Silmaril.Process.LPS.Probes.Files

/-! A closed syscall lifecycle using the opt-in loader specs. -/

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 32768

namespace Silmaril.Proofs.Elf.Link.Storeld.SysLoader

open Silmaril.Elf.Link.Storeld.SysLoader
open Silmaril.Process (Memory Access)
open Silmaril.Process.LPS
open Silmaril.Process.LPS.Machines
open Silmaril.Process.LPS.Probes (cstrOfList readCstrAux_of_list readBytesAux_of)

private def path : Fs.Path := [47, 110, 105, 120, 47, 115, 116, 111, 114, 101, 47, 102, 105, 120, 116, 117, 114, 101]
private def file : List Byte := [0x7f, 0x45, 0x92]
private def temp : Word := 0x10000
private def pathAddr : Word := 0x10100
private def probeAddr : Word := 0x300000
private def rxAddr : Word := 0x500000
private def rwAddr : Word := 0x501000

private def start : State :=
  ⟨(mkModel [(0, .channel 0), (1, .channel 1), (2, .channel 2)]
    ⟨[(temp, 4096)], [], [], 0, 0, 0x1000000, probeAddr, 0x2000000⟩
    InputStream.eof [(path, file)] none none none).withAddressSpace x86AddressSpace,
  ⟨[⟨temp.toNat, 4096, ⟨true, true, false⟩⟩],
    Memory.install (Memory.install ∅ temp.toNat (List.replicate 144 0)) pathAddr.toNat (path ++ [0])⟩⟩

private def applied (s : State) (m : Model) (e : SyscallEffect) : State :=
  ⟨m, applyMemoryEffect s.mem e⟩

private def openCall : Call := .openat pathAddr true

private def openEffect : SyscallEffect :=
  (mkEffect 3 [] []).withCopyins [(pathAddr, cstrAccessLenAux (openCall.input start.mem).mem pathAddr pathMax)]

private def opened : State :=
  applied start (start.model.withFds (fdInsert start.model.fds 3 (.file path 0))) openEffect

private def stat : List Byte :=
  statBytesX86 ⟨0, 1, 0o100444, 1, 0, 0, 0, file.length, 4096, 16, 0, 0, 0, 0, 0, 0⟩

private def statEffect : SyscallEffect := mkEffect 0 [(temp, stat)] []

private def stated : State := applied opened (opened.model.withStatpin path stat) statEffect

private def probeCall : Call := .mmap 0 3 1 2 3 0
private def probeEffect : SyscallEffect := loaderMapEffect probeAddr 4096 1 file
private def probed : State :=
  applied stated (loaderMapNext stated.model probeAddr 4096 1 false) probeEffect

private def reserveCall : Call := .mmap 0 8192 0 34 mmapFdNone 0
private def reserveEffect : SyscallEffect :=
  { ret := rxAddr, zeros := [], writes := [], unmaps := [(rxAddr, 8192)] }
private def reserved : State :=
  applied probed (probed.model.withVmmaps { probed.model.vmmaps with
    maps := (rxAddr, 8192) :: probed.model.vmmaps.maps
    noaccess := (rxAddr, 8192) :: probed.model.vmmaps.noaccess }) reserveEffect

private def rxCall : Call := .mmap rxAddr 2 5 18 3 0
private def rxEffect : SyscallEffect := loaderMapEffect rxAddr 4096 5 (file.take 4096)
private def rxMapped : State :=
  applied reserved (loaderMapNext reserved.model rxAddr 4096 5 true) rxEffect

private def rwCall : Call := .mmap rwAddr 1 3 18 3 0
private def rwEffect : SyscallEffect := loaderMapEffect rwAddr 4096 3 file
private def rwMapped : State :=
  applied rxMapped (loaderMapNext rxMapped.model rwAddr 4096 3 true) rwEffect

private def written : State :=
  ⟨rwMapped.model, { rwMapped.mem with bytes := Memory.install rwMapped.mem.bytes rwAddr.toNat [0x88] }⟩

private def protectCall : Call := .mprotect rwAddr 1 1
private def protectEffect : SyscallEffect := loaderProtectEffect rwAddr 4096 1
private def locked : State :=
  applied written (loaderProtectNext written.model rwAddr 4096 1) protectEffect

private def unmapEffect : SyscallEffect :=
  { ret := 0, writes := [], zeros := [], unmaps := [(probeAddr, 4096)] }
private def unmapped : State :=
  let m := locked.model
  let next := m.withVmmaps { m.vmmaps with
    maps := mapRemove m.vmmaps.maps probeAddr
    noaccess := mapsSubtract m.vmmaps.noaccess (uns probeAddr) (uns probeAddr + 4096) }
  applied locked (vmForgetRange (uns probeAddr) (uns probeAddr + 4096) next) unmapEffect

private def closed : State :=
  applied unmapped (unmapped.model.withFds (fdRemove unmapped.model.fds 3)) (mkEffect 0 [] [])

private theorem syscall_step {c : Call} {s out : State} {e : SyscallEffect} {ret : Word}
    (ok : c.spec (c.input s.mem) s.model (.ok e out.model []))
    (mem : out.mem = applyMemoryEffect s.mem e) (result : e.ret = ret)
    (success : ret.toInt ≥ 0) : Step (fun _ => 0) (.syscall c ret) s e out := by
  cases out
  cases mem
  exact Step.syscall ok result success

private theorem read_path : readCstr (openCall.input start.mem).mem pathAddr = .ok path := by
  have read : cstrOfList (path ++ [0]) pathMax = .ok path := by decide +kernel
  unfold readCstr
  rw [readCstrAux_of_list _ (path ++ [0]) _ _ ?_ (by rw [read]; decide)]
  · exact read
  · intro k bound
    have small : k < 4096 := by
      have len : (path ++ [0]).length = 19 := by decide
      omega
    have addr : (pathAddr + BitVec.ofNat 64 k).toNat = pathAddr.toNat + k := by
      change (0x10100 + k % 2 ^ 64) % 2 ^ 64 = 0x10100 + k
      rw [Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]
    have region : start.mem.permits .read (pathAddr.toNat + k) = true := by
      simp only [start, Memory.permits, List.any_cons, List.any_nil, Bool.or_false,
        Silmaril.Process.Permissions.allows, Bool.and_true, decide_eq_true_eq]
      change 0x10000 ≤ 0x10100 + k ∧ 0x10100 + k < 0x10000 + 4096
      have len : (path ++ [0]).length = 19 := by decide
      omega
    change viewByte start.mem .read _ = _
    simp only [viewByte, addr, region, ite_true]
    exact Memory.install_get _ _ _ _ bound

private theorem stat_buffer :
    readBytesMap (viewByte opened.mem .write) temp 144 = some (List.replicate 144 0) := by
  change readBytesAux (viewByte start.mem .write) temp 144 = _
  change readBytesAux (viewByte start.mem .write) temp (List.replicate 144 (0 : Byte)).length = _
  apply readBytesAux_of
  intro k bound
  have small : k < 144 := by simpa using bound
  have addr : (temp + BitVec.ofNat 64 k).toNat = temp.toNat + k := by
    change (0x10000 + k % 2 ^ 64) % 2 ^ 64 = 0x10000 + k
    rw [Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]
  have region : start.mem.permits .write (temp.toNat + k) = true := by
    simp only [start, Memory.permits, List.any_cons, List.any_nil, Bool.or_false,
      Silmaril.Process.Permissions.allows, Bool.and_true, decide_eq_true_eq]
    change 0x10000 ≤ 0x10000 + k ∧ 0x10000 + k < 0x10000 + 4096
    omega
  simp only [viewByte, addr, region, ite_true]
  change (Memory.install (Memory.install ∅ temp.toNat (List.replicate 144 0))
    pathAddr.toNat (path ++ [0])).get? (temp.toNat + k) = _
  rw [Memory.install_outside _ _ _ (temp.toNat + k) (.inl (by
    change 0x10000 + k < 0x10100
    omega))]
  exact Memory.install_get _ _ _ _ bound

private theorem stepOpen :
    Step (fun _ => 0) (.syscall openCall 3) start openEffect opened := by
  refine syscall_step ?_ rfl rfl (by decide)
  apply open_grant (path := path) (bs := file)
  · change openatStorePath (openCall.input start.mem) AT_FDCWD32 pathAddr (zw O_CLOEXEC) = some path
    unfold openatStorePath
    rw [read_path]
    have d : (fd32 AT_FDCWD32 == AT_FDCWD32) = true := by decide
    have f : (openResidue (zw O_CLOEXEC) == 0) = true := by decide
    have p : normalizedAbsolutePath path = true := by decide +kernel
    have r : referenceAbsolutePath path = false := by decide +kernel
    simp only [d, f, p, r, Bool.not_false, Bool.and_self, ite_true]
  · rfl
  · exact ⟨rfl, rfl⟩

private theorem stepStat :
    Step (fun _ => 0) (.syscall (.fstat 3 temp) 0) opened statEffect stated := by
  refine syscall_step ?_ rfl rfl (by decide)
  exact stat_grant _ _ _ _ path 0 file (List.replicate 144 0) stat rfl rfl
    (by decide) stat_buffer rfl (by decide +kernel) (by decide +kernel)

private theorem stepProbe :
    Step (fun _ => 0) (.syscall probeCall probeAddr) stated probeEffect probed := by
  refine syscall_step ?_ rfl rfl (by decide)
  refine file_map_grant (probeCall.input stated.mem) stated.model 0 3 1 3 0 probeAddr false path 0 file rfl rfl
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem stepReserve :
    Step (fun _ => 0) (.syscall reserveCall rxAddr) probed reserveEffect reserved := by
  refine syscall_step ?_ rfl rfl (by decide)
  exact reserve_grant (reserveCall.input probed.mem) probed.model rxAddr 8192 (by decide) (by decide)

private theorem stepRx :
    Step (fun _ => 0) (.syscall rxCall rxAddr) reserved rxEffect rxMapped := by
  refine syscall_step ?_ rfl rfl (by decide)
  exact file_map_grant (rxCall.input reserved.mem) reserved.model rxAddr 2 5 3 0 rxAddr true path 0 file rfl rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem stepRw :
    Step (fun _ => 0) (.syscall rwCall rwAddr) rxMapped rwEffect rwMapped := by
  refine syscall_step ?_ rfl rfl (by decide)
  exact file_map_grant (rwCall.input rxMapped.mem) rxMapped.model rwAddr 1 3 3 0 rwAddr true path 0 file rfl rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem stepWrite :
    Step (fun _ => 0) (.store rwAddr [0x88]) rwMapped (mkEffect 0 [(rwAddr, [0x88])] []) written := by
  apply Step.store
  have check : rwMapped.mem.checkSpan .write rwAddr.toNat 1 = true := by decide +kernel
  simp [Memory.writeBytes, check]

private theorem stepProtect :
    Step (fun _ => 0) (.syscall protectCall 0) written protectEffect locked := by
  refine syscall_step ?_ rfl rfl (by decide)
  exact protect_grant (protectCall.input written.mem) written.model rwAddr 1 1 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem stepUnmap :
    Step (fun _ => 0) (.syscall (.munmap probeAddr 3) 0) locked unmapEffect unmapped := by
  refine syscall_step ?_ rfl rfl (by decide)
  exact unmap_grant ((Call.munmap probeAddr 3).input locked.mem) locked.model probeAddr 3 (by decide) (by decide) (by decide) (by decide)

private theorem stepClose :
    Step (fun _ => 0) (.syscall (.close 3) 0) unmapped (mkEffect 0 [] []) closed :=
  Step.syscall (call := .close 3) (s := unmapped) (effect := mkEffect 0 [] [])
    (next := unmapped.model.withFds (fdRemove unmapped.model.fds 3)) (events := [])
    (close_grant ((Call.close 3).input unmapped.mem) unmapped.model 3 (.file path 0) rfl)
    rfl (by decide)

private theorem lifecycle_run :
    Run (fun _ => 0)
      [.syscall openCall 3, .syscall (.fstat 3 temp) 0, .syscall probeCall probeAddr,
        .syscall reserveCall rxAddr, .syscall rxCall rxAddr, .syscall rwCall rwAddr,
        .store rwAddr [0x88], .syscall protectCall 0, .syscall (.munmap probeAddr 3) 0,
        .syscall (.close 3) 0]
      [openEffect, statEffect, probeEffect, reserveEffect, rxEffect, rwEffect,
        mkEffect 0 [(rwAddr, [0x88])] [], protectEffect, unmapEffect, mkEffect 0 [] []]
      start closed :=
  .cons stepOpen <| .cons stepStat <| .cons stepProbe <| .cons stepReserve <| .cons stepRx <|
    .cons stepRw <| .cons stepWrite <| .cons stepProtect <| .cons stepUnmap <| .cons stepClose (.nil _)

private theorem probe_byte :
    probed.mem.bytes.get? probeAddr.toNat = some 0x7f := by
  have h : LinearEffect probeEffect := ⟨by simp [probeEffect, loaderMapEffect],
    by intro u hu; simp [probeEffect, loaderMapEffect] at hu; subst u; decide,
    by intro u hu; simp [probeEffect, loaderMapEffect, file] at hu; subst u; decide, rfl⟩
  change (applyMemoryEffect stated.mem probeEffect).bytes.get? _ = _
  rw [effect_bytes _ _ _ h]
  rfl

private theorem rx_full_page :
    rxMapped.mem.bytes.get? (rxAddr.toNat + 2) = some 0x92 := by
  have h : LinearEffect rxEffect := ⟨by simp [rxEffect, loaderMapEffect],
    by intro u hu; simp [rxEffect, loaderMapEffect] at hu; subst u; decide,
    by intro u hu; simp [rxEffect, loaderMapEffect, file] at hu; subst u; decide, rfl⟩
  change (applyMemoryEffect reserved.mem rxEffect).bytes.get? _ = _
  rw [effect_bytes _ _ _ h]
  rfl

private theorem locked_byte :
    locked.mem.bytes.get? rwAddr.toNat = some 0x88 := by
  change (protectRange written.mem rwAddr.toNat 4096 ⟨true, false, false⟩).bytes.get? _ = _
  rw [protectRange_bytes]
  exact Memory.install_get _ _ _ 0 (by decide)

example :
    closed.model.fsys.image = start.model.fsys.image ∧
    fdLookup closed.model.fds 3 = none ∧
    probed.mem.permits .read probeAddr.toNat = true ∧
    probed.mem.bytes.get? probeAddr.toNat = some 0x7f ∧
    reserved.mem.permits .read rxAddr.toNat = false ∧
    rxMapped.mem.permits .execute rxAddr.toNat = true ∧
    rxMapped.mem.bytes.get? (rxAddr.toNat + 2) = some 0x92 ∧
    locked.mem.bytes.get? rwAddr.toNat = some 0x88 ∧
    locked.mem.permits .write rwAddr.toNat = false ∧
    closed.mem.permits .read probeAddr.toNat = false :=
  ⟨run_filesystem lifecycle_run, rfl, rfl, probe_byte, rfl, rfl, rx_full_page, locked_byte, rfl, rfl⟩

end Silmaril.Proofs.Elf.Link.Storeld.SysLoader
