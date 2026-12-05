module

public import Silmaril.Elf.Link.Storeld.SysLoader.ExampleDefs
public import Silmaril.Elf.Link.Storeld.SysLoader.Sha256
import Silmaril.Elf.Link.Storeld.Example.Thms
import Silmaril.Process.LPS.Probes.Files
import Silmaril.X86.Link.Blob.Thms
import Silmaril.Proofs.Elf.Link.Storeld.SysLoader.Grants
import Silmaril.Proofs.Elf.Link.Storeld.SysLoader.CallEffects
import Silmaril.Proofs.Elf.Link.Storeld.SysLoader.Layout
import Silmaril.Proofs.Elf.Link.Storeld.SysLoader.Observations
import Silmaril.Proofs.Elf.Link.Storeld.SysLoader.Sound
import Silmaril.Proofs.Elf.Link.Storeld.SysLoader.MapNode
import Silmaril.Proofs.Elf.Link.Storeld.SysLoader.Filesystem
import Silmaril.Proofs.Elf.Link.Storeld.SysLoader.ExampleDigest

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 8192

namespace Silmaril.Proofs.Elf.Link.Storeld.SysLoader.Example

open Silmaril.Elf.Link.Storeld
open Silmaril.Elf.Link.Storeld.Example
open Silmaril.Elf.Link.Storeld.SysLoader
open Silmaril.Elf.Link.Storeld.SysLoader.Example
open Silmaril.Process (Access Memory addressLimit)
open Silmaril.Process.LPS
open Silmaril.Process.LPS.Machines
open Silmaril.X86.Ext
open Silmaril.X86.Link (Blob)

private def applied (s : State) (m : Model) (effect : SyscallEffect) : State :=
  ⟨m, applyMemoryEffect s.mem effect⟩

private def opening (s : State) (p : Placement) : SyscallEffect :=
  (mkEffect p.fd [] []).withCopyins [(p.path, cstrAccessLenAux (viewByte s.mem .read) p.path pathMax)]

private def opened (s : State) (node : Node) (p : Placement) : State :=
  ⟨s.model.withFds (fdInsert s.model.fds p.fd (.file node.image.name 0)), s.mem⟩

private def sized (s : State) (node : Node) (p : Placement) : State :=
  let m := (opened s node p).model
  ⟨m.withFds (fdInsert m.fds p.fd (.file node.image.name (word node.file.len))), s.mem⟩

private theorem seek_file_grant (i : SyscallInput) (m : Model) (fd off whence : Word)
    (path : Fs.Path) (data : List Byte) (pos base dest : Word)
    (file : Fs.lookup m.fs path = some data)
    (b : lseekBase whence pos (lenWord data) = some base)
    (d : lseekDest base off = some dest) :
    lseekFile fd off whence m path pos .file i m
      (.ok (mkEffect dest [] []) (m.withFds (fdInsert m.fds fd (.file path dest))) []) := by
  simp only [lseekFile, file, b, d]
  exact bind_ok rfl rfl

private theorem seek_grant (i : SyscallInput) (m : Model) (fd : Word) (node : Node)
    (desc : fdLookup m.fds fd = some (.file node.image.name 0))
    (file : Fs.lookup m.fsys.image node.image.name = some node.file.bytes.toList)
    (len : node.file.len < 2 ^ 63) :
    lseekSpec fd 0 (zw SEEK_END) i m
      (.ok (mkEffect (word node.file.len) [] [])
        (m.withFds (fdInsert m.fds fd (.file node.image.name (word node.file.len)))) []) := by
  have whence : ¬ SEEK_MAX < uns (zw SEEK_END) := by decide
  have base (v : Word) : lseekBase (zw SEEK_END) 0 v = some v := by
    unfold lseekBase
    have set : (uns (zw SEEK_END) == SEEK_SET) = false := by decide
    have cur : (uns (zw SEEK_END) == SEEK_CUR) = false := by decide
    have last : (uns (zw SEEK_END) == SEEK_END) = true := by decide
    rw [set, cur, last]
    rfl
  have lenWordEq : lenWord node.file.bytes.toList = word node.file.len := by
    unfold lenWord
    rw [bytes_length]
    rfl
  have dest : lseekDest (word node.file.len) 0 = some (word node.file.len) := by
    unfold lseekDest
    have w := word_nat (n := node.file.len) (by omega)
    have z : (0 : Word).toInt = 0 := by decide
    have h₁ : 0 ≤ (node.file.len : Int) := by omega
    have h₂ : (node.file.len : Int) < 2 ^ 63 := by omega
    simp only [uns, w, z, Int.add_zero, h₁, h₂, decide_true, Bool.and_self, ite_true]
    rfl
  simp only [lseekSpec, Sys.bind_getModel_iff, desc, whence, ite_false]
  exact seek_file_grant i m fd 0 (zw SEEK_END) node.image.name node.file.bytes.toList 0
    (word node.file.len) (word node.file.len) file (by rw [lenWordEq, base]) dest

private def mapEffect (file : Blob) (addr len prot off : Word) : SyscallEffect :=
  let n := pageRoundUp (uns len)
  loaderMapEffect addr (zw n) prot ((file.bytes.toList.drop off.toNat).take n.toNat)

private def fileMapped (s : State) (file : Blob) (addr len prot off : Word) (fixed : Bool) : State :=
  applied s (loaderMapNext s.model addr (zw (pageRoundUp (uns len))) prot fixed)
    (mapEffect file addr len prot off)

private theorem mapped_file_step {s : State} {file : Blob} {hint addr len prot fd off : Word}
    (fixed : Bool) {name : Fs.Path} {pos : Word}
    (desc : fdLookup s.model.fds (fd32 fd) = some (.file name pos))
    (bytes : Fs.lookup s.model.fsys.image name = some file.bytes.toList)
    (nonempty : wIs0 len = false) (alignment : mmapOffAlignedB off = true)
    (hintOk : if fixed then mmapOffAlignedB hint = true else wIs0 hint = true)
    (protOk : uns prot ≤ PROT_READ + PROT_WRITE + PROT_EXEC)
    (bounds : loaderMapBounds s.model addr (pageRoundUp (uns len)))
    (place : let n := zw (pageRoundUp (uns len))
      if fixed then addr = hint ∧ regionFree s.model.vmmaps.reserved addr n = true
      else regionFree (s.model.vmmaps.reserved ++ s.model.vmmaps.maps) addr n = true)
    (budget : vmBackingWithinLimit (fileMapped s file addr len prot off fixed).model = true)
    (success : addr.toInt ≥ 0) :
    Step sha256 (.syscall (.mmap hint len prot (zw (MAP_PRIVATE + if fixed then MAP_FIXED else 0)) fd off) addr)
      s (mapEffect file addr len prot off) (fileMapped s file addr len prot off fixed) := by
  let c := Call.mmap hint len prot (zw (MAP_PRIVATE + if fixed then MAP_FIXED else 0)) fd off
  have ok : c.spec (c.input s.mem) s.model
      (.ok (mapEffect file addr len prot off) (fileMapped s file addr len prot off fixed).model []) :=
    file_map_grant (c.input s.mem) s.model hint len prot fd off addr fixed name pos file.bytes.toList
      desc bytes nonempty alignment hintOk protOk bounds place budget
  exact Step.syscall (call := c) (s := s) ok (show (mapEffect file addr len prot off).ret = addr from rfl) success

private theorem check_probe_blob (b : Blob) (ok : checkStoreldWf b = true) :
    checkStoreldWf (Blob.ofBytes b.bytes) = true := by
  have sameLen : (Blob.ofBytes b.bytes).len = b.len := by
    simp [Blob.ofBytes, Blob.bytes, Blob.bytesOf]
  have read (b' : Blob) (o w : Nat) : Silmaril.Elf.Link.DynElf.blobRead b' o w =
      Silmaril.Formats.ELF.readLE b'.bytes o w := by
    exact (Blob.readLE_bytesOf _ _ _ _).symm
  have sameRead : Silmaril.Elf.Link.DynElf.blobRead (Blob.ofBytes b.bytes) = Silmaril.Elf.Link.DynElf.blobRead b := by
    funext o w
    rw [read, read, Blob.bytes_ofBytes]
  have sameParse : parse (Blob.ofBytes b.bytes) = parse b := by
    unfold parse
    rw [sameLen, sameRead]
  have sameValid (im : Silmaril.Elf.Link.Storeld.Image) : im.Valid (Blob.ofBytes b.bytes) ↔ im.Valid b := by
    simp only [Silmaril.Elf.Link.Storeld.Image.Valid, LoadValid, sameLen]
  cases parsed : parse b with
  | none => simp [checkStoreldWf, parsed] at ok
  | some im =>
    simp only [checkStoreldWf, sameParse, parsed, decide_eq_true_eq] at ok ⊢
    exact (sameValid im).mpr ok

private theorem checked_fixture {b : Blob} {im : Silmaril.Elf.Link.Storeld.Image}
    (h : parse b = some im) (valid : im.Valid b) : checkStoreldWf b = true := by
  simp [checkStoreldWf, h, valid]

private theorem probed_file {s : State} {b : Blob} {addr n : Word} {hash : Digest}
    (length : b.len ≤ (zw (pageRoundUp (uns n))).toNat)
    (bound : addr.toNat + (zw (pageRoundUp (uns n))).toNat ≤ addressLimit)
    (positive : addr.toNat < addressLimit)
    (checked : checkStoreldWf b = true)
    (authenticated : sha256 b.bytes.toList = hash) :
    let m := fileMapped s b addr n 1 0 false
    Step sha256 (.probe addr b hash) m (mkEffect 0 [] []) m := by
  let n' := zw (pageRoundUp (uns n))
  let m := fileMapped s b addr n 1 0 false
  have bLen := bytes_length b
  have take : b.bytes.toList.take (pageRoundUp (uns n)).toNat = b.bytes.toList := by
    apply List.take_of_length_le
    rw [bLen]
    have hzw : n'.toNat ≤ (pageRoundUp (uns n)).toNat := by
      change (zw (pageRoundUp (uns n))).toNat ≤ (pageRoundUp (uns n)).toNat
      rw [round_nat, Int.toNat_natCast]
      exact Nat.mod_le (pageUp n.toNat) (2 ^ 64)
    exact length.trans hzw
  have memEq : m.mem = applyMemoryEffect s.mem (loaderMapEffect addr n' 1 b.bytes.toList) := by
    simp only [m, fileMapped, applied, mapEffect, show (0 : Word).toNat = 0 from rfl, List.drop_zero, take]
    rfl
  have byteLength : b.bytes.toList.length ≤ n'.toNat := bLen ▸ length
  refine Step.probe (bytes := b.bytes.toList) ?_ rfl ?_ authenticated
  · rw [← bLen]
    apply Memory.readWith_eq
    · rw [Memory.Permitted, Memory.checkSpan_iff, bLen]
      refine ⟨positive, by omega, fun k hk => ?_⟩
      rw [memEq, mapped_permissions byteLength bound (by omega) .read]
      rfl
    · intro k hk
      rw [memEq, mapped_byte byteLength bound (by omega), List.getElem?_eq_getElem hk]
      rfl
  · simpa only [Array.toArray_toList] using check_probe_blob b checked

private def dropEffect (addr len : Word) : SyscallEffect :=
  { ret := 0, writes := [], zeros := [], unmaps := [(addr, zw (pageRoundUp (uns len)))] }

private def dropped (s : State) (addr len : Word) : State :=
  let n := zw (pageRoundUp (uns len))
  let m := s.model
  let next := m.withVmmaps { m.vmmaps with
    maps := mapRemove m.vmmaps.maps addr
    noaccess := mapsSubtract m.vmmaps.noaccess (uns addr) (uns addr + uns n) }
  applied s (vmForgetRange (uns addr) (uns addr + uns n) next) (dropEffect addr len)

private def reserveEffect (addr len : Word) : SyscallEffect :=
  { ret := addr, zeros := [], writes := [], unmaps := [(addr, zw (pageRoundUp (uns len)))] }

private def reserved (s : State) (addr len : Word) : State :=
  let n := zw (pageRoundUp (uns len))
  let m := s.model
  applied s (m.withVmmaps { m.vmmaps with
    maps := (addr, n) :: m.vmmaps.maps
    noaccess := (addr, n) :: m.vmmaps.noaccess }) (reserveEffect addr len)

private def beforeLoads (s : State) (node : Node) (p : Placement) : State :=
  let n := word node.file.len
  let probe := fileMapped (sized s node p) node.file p.probe n 1 0 false
  reserved (dropped probe p.probe n) node.base (word node.image.maxEnd)

private def prefixEffects (s : State) (node : Node) (p : Placement) : List SyscallEffect :=
  let n := word node.file.len
  [mkEffect 0 [] [], opening s p, mkEffect n [] [], mapEffect node.file p.probe n 1 0, mkEffect 0 [] [],
    dropEffect p.probe n, reserveEffect node.base (word node.image.maxEnd)]

private def prefixOps (node : Node) (p : Placement) : List Op :=
  [.path p.path node.image.name, .syscall (.openat p.path false) p.fd,
      .syscall (.seekEnd p.fd) (word node.file.len),
      .syscall (.mmap 0 (word node.file.len) 1 2 p.fd 0) p.probe,
      .probe p.probe node.file node.digest, .syscall (.munmap p.probe (word node.file.len)) 0,
      .syscall (.mmap 0 (word node.image.maxEnd) 0 34 mmapFdNone 0) node.base]

private theorem upstream_map (node : Node) (p : Placement) :
    mapNode .upstream node p = prefixOps node p ++
      (node.image.loads.flatMap (mapLoad node.base p.fd) ++ [.syscall (.close p.fd) 0]) := by
  rfl

private theorem prefix_run (s : State) (node : Node) (p : Placement)
    (read : readCstr (viewByte s.mem .read) p.path = .ok node.image.name)
    (normal : normalizedAbsolutePath node.image.name = true)
    (nonref : referenceAbsolutePath node.image.name = false)
    (files : Fs.lookup s.model.fsys.image node.image.name = some node.file.bytes.toList)
    (fd : fdLookup s.model.fds p.fd = none ∧ p.fd = allocFd s.model.fds)
    (len : node.file.len < 2 ^ 63) (nonempty : wIs0 (word node.file.len) = false)
    (fd32eq : fd32 p.fd = p.fd)
    (readable : node.file.len ≤ (zw (pageRoundUp (uns (word node.file.len)))).toNat)
    (fits : p.probe.toNat + (zw (pageRoundUp (uns (word node.file.len)))).toNat ≤ addressLimit)
    (probeRet : p.probe.toInt ≥ 0)
    (probeBounds : loaderMapBounds (sized s node p).model p.probe (pageRoundUp (uns (word node.file.len))))
    (probeFree : let m := (sized s node p).model
      regionFree (m.vmmaps.reserved ++ m.vmmaps.maps) p.probe (zw (pageRoundUp (uns (word node.file.len)))) = true)
    (budget : vmBackingWithinLimit (fileMapped (sized s node p) node.file p.probe (word node.file.len) 1 0 false).model = true)
    (checked : checkStoreldWf node.file = true)
    (digest : sha256 node.file.bytes.toList = node.digest)
    (probeTask : uns p.probe + pageRoundUp (uns (word node.file.len)) ≤ taskSizeMaxX86)
    (hasProbe : mapHas (fileMapped (sized s node p) node.file p.probe (word node.file.len) 1 0 false).model.vmmaps.maps
      p.probe (zw (pageRoundUp (uns (word node.file.len)))) = true)
    (spanNonempty : wIs0 (word node.image.maxEnd) = false)
    (spanRet : node.base.toInt ≥ 0)
    (spanChosen : let len := word node.file.len
      let m := (dropped (fileMapped (sized s node p) node.file p.probe len 1 0 false) p.probe len).model
      let n := pageRoundUp (uns (word node.image.maxEnd))
      uns node.base % Silmaril.Process.LPS.pageSize = 0 ∧ 0 < uns node.base ∧
        uns node.base + n ≤ allocTop m.vmmaps ∧
        regionFree (m.vmmaps.reserved ++ m.vmmaps.maps) node.base (zw n) = true) :
    Run sha256 (prefixOps node p)
      (prefixEffects s node p) s (beforeLoads s node p) := by
  have path := store_path (i := (Call.openat p.path false).input s.mem) false read normal nonref
  have fdNonneg : p.fd.toInt ≥ 0 := by
    rw [← fd32eq]
    unfold fd32 abiLow32 zw
    rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le]
    · exact Int.emod_nonneg _ (by decide)
    · have := Int.emod_nonneg (uns p.fd) (by decide : (2 ^ 32 : Int) ≠ 0)
      omega
    · have := Int.emod_lt_of_pos (uns p.fd) (by decide : (0 : Int) < 2 ^ 32)
      omega
  have lenSign : (word node.file.len).toInt ≥ 0 := by
    unfold word
    rw [BitVec.toInt_ofNat', Int.bmod_eq_of_le] <;> omega
  let n := word node.file.len
  let probe := fileMapped (sized s node p) node.file p.probe n 1 0 false
  let drop := dropped probe p.probe n
  have openStep : Step sha256 (.syscall (.openat p.path false) p.fd) s (opening s p) (opened s node p) :=
    syscall_step (open_grant _ _ _ _ _ _ _ path files fd) rfl rfl fdNonneg
  have seekStep : Step sha256 (.syscall (.seekEnd p.fd) n) (opened s node p)
      (mkEffect n [] []) (sized s node p) := by
    refine syscall_step (call := .seekEnd p.fd) (s := opened s node p) (out := sized s node p)
      (seek_grant _ _ _ node ?_ files len) rfl rfl lenSign
    change fdLookup (fdInsert s.model.fds p.fd (.file node.image.name 0)) p.fd = _
    simp only [fdLookup, fdInsert, beq_self_eq_true, ite_true]
  have probeStep : Step sha256 (.syscall (.mmap 0 n 1 2 p.fd 0) p.probe) (sized s node p)
      (mapEffect node.file p.probe n 1 0) probe := by
    refine mapped_file_step false (name := node.image.name) (pos := n) ?_ files nonempty
      (by decide) (by decide) (by decide) probeBounds probeFree budget probeRet
    rw [fd32eq]
    change fdLookup (fdInsert (opened s node p).model.fds p.fd (.file node.image.name n)) p.fd = _
    simp only [fdLookup, fdInsert, beq_self_eq_true, ite_true]
  have checkStep := probed_file (s := sized s node p) (n := n) readable fits
    (show p.probe.toNat < addressLimit from p.probe.isLt) checked digest
  have dropStep : Step sha256 (.syscall (.munmap p.probe n) 0) probe (dropEffect p.probe n) drop :=
    syscall_step (unmap_grant _ _ _ _ probeBounds.2.2.2.1 nonempty probeTask hasProbe)
      rfl rfl (by decide)
  have reserveStep : Step sha256 (.syscall (.mmap 0 (word node.image.maxEnd) 0 34 mmapFdNone 0) node.base)
      drop (reserveEffect node.base (word node.image.maxEnd)) (beforeLoads s node p) :=
    syscall_step (reserve_grant _ _ _ _ spanNonempty spanChosen) rfl rfl spanRet
  exact .cons (.path read) <| .cons openStep <| .cons seekStep <| .cons probeStep <|
    .cons checkStep <| .cons dropStep <| .cons reserveStep (.nil _)

private def anonMapped (s : State) (a n : Word) : State :=
  let m := s.model
  applied s (withMmapReplacement 50 a n (m.withVmmaps (mmapFixedRwNext m.vmmaps a n)))
    (mkEffect a [] [(a, n)])

private theorem anon_step (s : State) (a n : Word)
    (length : zw (pageRoundUp (uns n)) = n) (nonempty : wIs0 n = false)
    (wrap : ¬ twoPow64 ≤ uns a + pageRoundUp (uns n))
    (top : uns a + pageRoundUp (uns n) ≤ allocTop s.model.vmmaps)
    (aligned : uns a % Silmaril.Process.LPS.pageSize = 0) (pos : 0 < uns a)
    (hits : (regionFree s.model.vmmaps.reserved a n && mapContains s.model.vmmaps.maps a n) = true)
    (budget : mmapFixedRwBudgetOk 50 s.model a n = true) (ret : a.toInt ≥ 0) :
    Step sha256 (.syscall (.mmap a n 3 50 mmapFdNone 0) a) s (mkEffect a [] [(a, n)]) (anonMapped s a n) := by
  refine syscall_step ?_ rfl rfl ret
  change mmapLoaderSpec a n 3 50 mmapFdNone 0 _ _ _
  have al : mmapOffAlignedB 0 = true := by decide
  have an : mmapAnonB 50 = true := by decide
  have rw : mmapModeledB 3 50 0 = false := by decide
  have np : mmapNoaccessB 3 50 0 = false := by decide
  have fnp : mmapFixedNoaccessB 3 50 0 = false := by decide
  have frw : mmapFixedRwB 3 50 0 = true := by decide
  have ref : mmapReferenceRequest n 3 50 0 = true := by
    unfold mmapReferenceRequest
    rw [al, an, frw]
    simp
  simp only [mmapLoaderSpec, ref, ite_true, mmapSpec, al, an, rw, np, fnp, frw, Bool.not_true,
    Bool.false_eq_true, ite_false, nonempty, mmapFixedBounds, wrap, Sys.bind_getModel_iff, top,
    aligned, pos, decide_true, length, hits]
  exact Or.inr (Or.inl (bind_ok (a := ()) ⟨(), budget, rfl⟩ (bind_ok rfl rfl)))

private def storeState (s : State) (addr : Word) (bytes : List Byte) : State :=
  ⟨s.model, { s.mem with bytes := Memory.install s.mem.bytes addr.toNat bytes }⟩

private theorem store_step (s : State) (addr : Word) (bytes : List Byte)
    (h : s.mem.Permitted .write addr.toNat bytes.length) :
    Step sha256 (.store addr bytes) s (mkEffect 0 [(addr, bytes)] []) (storeState s addr bytes) := by
  apply Step.store
  unfold Memory.writeBytes
  change (if s.mem.checkSpan .write addr.toNat bytes.length then
    some { s.mem with bytes := Memory.install s.mem.bytes addr.toNat bytes } else none) = _
  have hh : s.mem.checkSpan .write addr.toNat bytes.length = true := h
  simp only [hh, ite_true]

private theorem store_perm (s : State) (addr : Word) (data : List Byte)
    (access : Access) (a n : Nat) :
    (storeState s addr data).mem.Permitted access a n ↔ s.mem.Permitted access a n := by
  rfl

private theorem read_after_store (s : State) (writeAddr : Word) (written : List Byte)
    (readAddr n : Nat) (bytes : List Byte) (h : s.mem.readBytes readAddr n = some bytes)
    (before : writeAddr.toNat + written.length ≤ readAddr) :
    (storeState s writeAddr written).mem.readBytes readAddr n = some bytes := by
  rw [← Memory.readWith_length h]
  apply Memory.readWith_eq
  · rw [store_perm, Memory.readWith_length h]
    exact Memory.readWith_permitted h
  · intro k hk
    change (Memory.install s.mem.bytes writeAddr.toNat written).get? (readAddr + k) = _
    rw [Memory.install_outside _ _ _ _ (.inr (by omega))]
    exact Memory.readWith_get h k hk

private def closeState (s : State) (fd : Word) : State :=
  ⟨s.model.withFds (fdRemove s.model.fds fd), s.mem⟩

private theorem close_step (s : State) (fd : Word) (entry : FdEntry)
    (h : fdLookup s.model.fds fd = some entry) :
    Step sha256 (.syscall (.close fd) 0) s (mkEffect 0 [] []) (closeState s fd) :=
  syscall_step (close_grant _ _ _ _ h) rfl rfl (by decide)

private def lockEffect (addr len : Word) : SyscallEffect :=
  loaderProtectEffect addr (zw (pageRoundUp (uns len))) 1

private def locked (s : State) (addr len : Word) : State :=
  let n := zw (pageRoundUp (uns len))
  applied s (loaderProtectNext s.model addr n 1) (loaderProtectEffect addr n 1)

private theorem lock_step (s : State) (addr len : Word)
    (declined : mprotectReferenceRequest s.model addr len 1 = false)
    (access : accessOkbFor s.model.addressSpace addr (pageRoundUp (uns len)) = true)
    (mapped : loaderPagesMapped s.model.vmmaps addr (pageRoundUp (uns len)) = true)
    (budget : vmBackingWithinLimit (locked s addr len).model = true) :
    Step sha256 (.syscall (.mprotect addr len 1) 0) s
      (lockEffect addr len) (locked s addr len) := by
  let call := Call.mprotect addr len 1
  let effect := lockEffect addr len
  have ok : call.spec (call.input s.mem) s.model (.ok effect (locked s addr len).model []) :=
    protect_grant (call.input s.mem) s.model addr len 1 declined (by decide) access mapped budget
  exact Step.syscall (s := s) (call := call) ok (show effect.ret = 0 from rfl) (by decide)

private def relocatedState (s : State) (addr base : Word) (old : List Byte) : State :=
  storeState s addr (leBytes (BitVec.ofNat 64 (leValue old) + base) 8)

private theorem relocate_step (s : State) (addr base : Word) (old : List Byte)
    (read : s.mem.readBytes addr.toNat 8 = some old)
    (write : s.mem.Permitted .write addr.toNat 8) :
    Step sha256 (.relocate addr base) s
      (mkEffect 0 [(addr, leBytes (BitVec.ofNat 64 (leValue old) + base) 8)] [])
      (relocatedState s addr base old) := by
  apply Step.relocate read
  have h : s.mem.checkSpan .write addr.toNat (leBytes (BitVec.ofNat 64 (leValue old) + base) 8).length = true := by
    rw [length_leBytes]
    exact write
  simp only [Memory.writeBytes, h, ite_true]

theorem files_present : FilesPresent closure initial.model := by
  intro i
  obtain ⟨i, hi⟩ := i
  change i < 3 at hi
  interval_cases i <;> rfl

def buffers (a : Nat) : Prop := 0xa00000 ≤ a ∧ a < 0xa04000

theorem index_cases (i : closure.Index) : i = leafIndex ∨ i = counterIndex ∨ i = closure.root := by
  obtain ⟨n, hn⟩ := i
  change n < 3 at hn
  interval_cases n <;> simp [leafIndex, counterIndex, Silmaril.Elf.Link.Storeld.Example.closure]

def fixtureFrame (a : Nat) : Prop := returnFrame a ∨ buffers a

private theorem fixture_path (i : closure.Index) :
    normalizedAbsolutePath (closure.node i).image.name = true ∧
      referenceAbsolutePath (closure.node i).image.name = false := by
  rcases index_cases i with rfl | rfl | rfl <;> decide +kernel

theorem fixture_placement : PlanPlacement .upstream closure place fixtureFrame := by
  constructor
  · intro i a ha h
    rcases index_cases i with rfl | rfl | rfl
    all_goals
      first
      | change 0x400000 ≤ a ∧ a < 0x401000 at h
      | change 0x500000 ≤ a ∧ a < 0x503000 at h
      | change 0x600000 ≤ a ∧ a < 0x602000 at h
      rcases ha with hret | hbuf
      · change 0x900008 ≤ a ∧ a < 0x900010 at hret
        exact (by omega : False)
      · unfold buffers at hbuf
        exact (by omega : False)
  · intro i a ha
    have probe : (place i).probe.toNat = 0x300000 := rfl
    have len : pageUp (closure.node i).file.len ≤ 8192 := by
      rcases index_cases i with rfl | rfl | rfl <;> decide +kernel
    apply Or.inr
    rw [probe]
    rcases ha with h | ⟨j, h⟩
    · rcases h with hret | hbuf
      · change 0x900008 ≤ a ∧ a < 0x900010 at hret
        omega
      · unfold buffers at hbuf
        omega
    · rcases index_cases j with rfl | rfl | rfl
      · change 0x400000 ≤ a ∧ a < 0x401000 at h; omega
      · change 0x500000 ≤ a ∧ a < 0x503000 at h; omega
      · change 0x600000 ≤ a ∧ a < 0x602000 at h; omega
  · intro h
    cases h

private theorem cstr_congr (f g : Word → Option Byte) (a : Word) (n : Nat)
    (h : ∀ k < n, f (a + word k) = g (a + word k)) :
    readCstrAux f a n = readCstrAux g a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have first := h 0 (by omega)
    change f (a + 0) = g (a + 0) at first
    have zero : a + (0 : Word) = a := BitVec.add_zero a
    have first' : f a = g a := (congrArg f zero).symm.trans (first.trans (congrArg g zero))
    have tail := ih (a + 1) (fun k hk => by
      change f (a + 1 + BitVec.ofNat 64 k) = g (a + 1 + BitVec.ofNat 64 k)
      rw [Probes.shift_succ]
      exact h (k + 1) (by omega))
    simp only [readCstrAux, first', tail]

private def pathBytes (i : closure.Index) : List Byte :=
  let path : Fs.Path := (closure.node i).image.name
  path ++ [0]

private theorem path_size (i : closure.Index) : (pathBytes i).length ≤ 4096 := by
  rcases index_cases i with rfl | rfl | rfl <;> decide +kernel

private theorem at_path (i : closure.Index) : (place i).path.toNat = 0xa00000 + 4096 * i.val := by
  apply offset_nat (base := 0xa00000)
  change 0xa00000 + 4096 * i.val < 2 ^ 64
  have h := i.isLt
  change i.val < 3 at h
  omega

private theorem initial_path (i : closure.Index) :
    readCstr (viewByte initial.mem .read) (place i).path = .ok (closure.node i).image.name := by
  have parsed : Probes.cstrOfList (pathBytes i) pathMax = .ok (closure.node i).image.name := by
    rcases index_cases i with rfl | rfl | rfl <;> decide +kernel
  unfold readCstr
  rw [Probes.readCstrAux_of_list _ (pathBytes i) _ _ ?_ (by rw [parsed]; intro h; cases h)]
  · exact parsed
  · intro k hk
    have len := path_size i
    have hi : i.val < 3 := i.isLt
    let a := (place i).path.toNat + k
    have addr : ((place i).path + BitVec.ofNat 64 k).toNat = a := offset_nat (by rw [at_path]; omega)
    have lower : 0xa00000 ≤ a := by dsimp [a]; rw [at_path]; omega
    have upper : a < 0xa03000 := by dsimp [a]; rw [at_path]; omega
    have perms : initial.mem.permits .read a = true := by
      have h : 0xa00000 ≤ a ∧ a < 0xa04000 := by omega
      simp [initial, Silmaril.Elf.Link.Storeld.SysLoader.Example.initialMemory, Memory.permits, Silmaril.Process.Region.Contains,
        Silmaril.Process.Permissions.allows, h]
    simp only [viewByte, addr, perms, ite_true, ← Std.ExtHashMap.get?_eq_getElem?]
    let stack := Memory.install ∅ initialSP.toNat (leBytes returnPC 8)
    let placed := fun m j => Memory.install m (place j).path.toNat (pathBytes j)
    have order : List.finRange closure.nodes.size = [leafIndex, counterIndex, closure.root] := by decide
    change (Memory.install ((List.finRange closure.nodes.size).foldl placed stack)
      0xa03000 (List.replicate 144 0)).get? a = _
    rw [Memory.install_outside _ _ _ _ (.inl upper), order]
    have outside (j : closure.Index) (ne : i ≠ j) :
        a < (place j).path.toNat ∨ (place j).path.toNat + (pathBytes j).length ≤ a := by
      have h := path_size j
      have ne : i.val ≠ j.val := fun eq => ne (Fin.ext eq)
      unfold a
      rw [at_path i, at_path j]
      omega
    have lnc : leafIndex ≠ counterIndex := by decide
    have lnr : leafIndex ≠ closure.root := by decide
    have cnr : counterIndex ≠ closure.root := by decide
    simp only [List.foldl_cons, List.foldl_nil]
    rcases index_cases i with rfl | rfl | rfl
    · change (Memory.install (Memory.install (Memory.install stack _ (pathBytes leafIndex)) _
        (pathBytes counterIndex)) _ (pathBytes closure.root)).get? a = _
      rw [Memory.install_outside _ _ _ _ (outside _ lnr), Memory.install_outside _ _ _ _ (outside _ lnc)]
      exact Memory.install_get _ _ _ _ hk
    · change (Memory.install (Memory.install (Memory.install stack _ (pathBytes leafIndex)) _
        (pathBytes counterIndex)) _ (pathBytes closure.root)).get? a = _
      rw [Memory.install_outside _ _ _ _ (outside _ cnr)]
      exact Memory.install_get _ _ _ _ hk
    · exact Memory.install_get _ _ _ _ hk

private theorem path_read {s : State} (i : closure.Index)
    (frame : ∀ a, buffers a → SameMemoryAt initial.mem s.mem a) :
    readCstr (viewByte s.mem .read) (place i).path = .ok (closure.node i).image.name := by
  rw [← initial_path i]
  apply cstr_congr
  intro k hk
  have path : (place i).path.toNat = 0xa00000 + 4096 * i.val :=
    offset_nat (base := 0xa00000) (by change 0xa00000 + 4096 * i.val < 2 ^ 64; have h := i.isLt; change i.val < 3 at h; omega)
  have hi : i.val < 3 := i.isLt
  have small : k < 4096 := hk
  have eq : ((place i).path + word k).toNat = (place i).path.toNat + k := offset_nat (by omega)
  obtain ⟨byte, perm⟩ := frame ((place i).path + word k).toNat (by unfold buffers; rw [eq, path]; omega)
  simp only [viewByte, perm .read]
  rw [← Std.ExtHashMap.get?_eq_getElem?, ← Std.ExtHashMap.get?_eq_getElem?, byte]

private def rootPrep : State := beforeLoads initial (closure.node closure.root) (place closure.root)
private def rootRx : State := fileMapped rootPrep rootFile rootBase 4096 5 0 true
private def rootRw : State := anonMapped rootRx 0x601000 4096
private def rootMapped : State := closeState rootRw 3
private def rootEffects : List SyscallEffect :=
  prefixEffects initial (closure.node closure.root) (place closure.root) ++
    [mapEffect rootFile rootBase 4096 5 0, mkEffect 0x601000 [] [(0x601000, 4096)], mkEffect 0 [] []]

private theorem root_run : Run sha256 (mapNode .upstream (closure.node closure.root) (place closure.root))
    rootEffects initial rootMapped := by
  have setupRun := prefix_run initial (closure.node closure.root) (place closure.root)
    (path_read closure.root (fun _ _ => .refl _ _)) (fixture_path closure.root).1
    (fixture_path closure.root).2 (files_present closure.root) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
    (checked_fixture (closure_valid.parsed closure.root) (closure_valid.checked closure.root))
    root_sha256 (by decide) (by decide) (by decide) (by decide) (by decide)
  have rx := mapped_file_step (s := rootPrep) (file := rootFile) (hint := rootBase) (addr := rootBase)
    (len := 4096) (prot := 5) (fd := 3) (off := 0) true (name := rootImage.name)
    (by rfl) (files_present closure.root) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have rw := anon_step rootRx 0x601000 4096 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have close := close_step rootRw 3 (.file rootImage.name 1041) rfl
  rw [upstream_map]
  change Run sha256 (prefixOps (closure.node closure.root) (place closure.root) ++
    [.syscall (.mmap rootBase 4096 5 18 3 0) rootBase, .syscall (.mmap 0x601000 4096 3 50 mmapFdNone 0) 0x601000,
      .syscall (.close 3) 0]) _ _ _
  exact run_append setupRun (.cons rx (.cons rw (.cons close (.nil _))))

private theorem root_observations :
    Framed (cleared closure.root fixtureFrame) rootEffects ∧
      ∀ p ∈ (closure.node closure.root).image.loads,
        SegmentPermissions rootMapped.mem (closure.node closure.root).base p ∧
        SegmentBytes rootMapped.mem (closure.node closure.root).base (closure.node closure.root).file p :=
  map_node closure_valid fixture_placement files_present root_run

private def counterPrep : State := beforeLoads rootMapped (closure.node counterIndex) (place counterIndex)
private def counterRx : State := fileMapped counterPrep counterFile counterBase 4096 5 0 true
private def counterSlots : State := anonMapped counterRx 0x501000 4096
private def counterRw : State := fileMapped counterSlots counterFile 0x502000 4096 3 4096 true
private def counterBss : State := storeState counterRw 0x502018 (List.replicate 4072 0)
private def counterMapped : State := closeState counterBss 3
private def counterEffects : List SyscallEffect :=
  prefixEffects rootMapped (closure.node counterIndex) (place counterIndex) ++
    [mapEffect counterFile counterBase 4096 5 0, mkEffect 0x501000 [] [(0x501000, 4096)],
      mapEffect counterFile 0x502000 4096 3 4096, mkEffect 0 [(0x502018, List.replicate 4072 0)] [],
      mkEffect 0 [] []]

private theorem counter_run : Run sha256 (mapNode .upstream (closure.node counterIndex) (place counterIndex))
    counterEffects rootMapped counterMapped := by
  have setupRun := prefix_run rootMapped (closure.node counterIndex) (place counterIndex)
    (path_read counterIndex (fun _ hk => root_observations.1.same root_run (.inl (.inr hk))))
    (fixture_path counterIndex).1 (fixture_path counterIndex).2
    (files_present counterIndex) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (checked_fixture (closure_valid.parsed counterIndex) (closure_valid.checked counterIndex))
    counter_sha256 (by decide) (by decide) (by decide) (by decide) (by decide)
  have rx := mapped_file_step (s := counterPrep) (file := counterFile) (hint := counterBase) (addr := counterBase)
    (len := 4096) (prot := 5) (fd := 3) (off := 0) true (name := counterImage.name)
    (by rfl) (files_present counterIndex) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have anon := anon_step counterRx 0x501000 4096 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have rw := mapped_file_step (s := counterSlots) (file := counterFile) (hint := 0x502000) (addr := 0x502000)
    (len := 4096) (prot := 3) (fd := 3) (off := 4096) true (name := counterImage.name)
    (by rfl) (files_present counterIndex) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have bss : counterRw.mem.Permitted .write 0x502018 (List.replicate 4072 (0 : Byte)).length := by
    rw [Memory.Permitted, Memory.checkSpan_iff, List.length_replicate]
    refine ⟨by decide, by decide, ?_⟩
    intro k hk
    have loc : 0x502018 + k = (0x502000 : Word).toNat + (24 + k) := by
      change 0x502018 + k = 0x502000 + (24 + k)
      omega
    let n := pageRoundUp (uns (4096 : Word))
    have intLength : n.toNat = 4096 := by decide +kernel
    have wordLength : (zw n).toNat = 4096 := by decide +kernel
    have small : 24 + k < (zw n).toNat := by rw [wordLength]; omega
    let payload := (counterFile.bytes.toList.drop (4096 : Word).toNat).take n.toNat
    have payloadLength : payload.length ≤ (zw n).toNat :=
      (List.length_take_le n.toNat _).trans (by rw [intLength, wordLength])
    have observe := mapped_permissions (mem := counterSlots.mem) (a := 0x502000) (n := zw n)
      (prot := 3) (bs := payload) (k := 24 + k) payloadLength (by decide +kernel) small .write
    rw [loc]
    exact observe
  have close := close_step counterBss 3 (.file counterImage.name 4120) rfl
  rw [upstream_map]
  change Run sha256 (prefixOps (closure.node counterIndex) (place counterIndex) ++
    [.syscall (.mmap counterBase 4096 5 18 3 0) counterBase, .syscall (.mmap 0x501000 4096 3 50 mmapFdNone 0) 0x501000,
      .syscall (.mmap 0x502000 4096 3 18 3 4096) 0x502000, .store 0x502018 (List.replicate 4072 0),
      .syscall (.close 3) 0]) _ _ _
  exact run_append setupRun (.cons rx (.cons anon (.cons rw (.cons (store_step _ _ _ bss) (.cons close (.nil _))))))

private theorem counter_observations :
    Framed (cleared counterIndex fixtureFrame) counterEffects ∧
      ∀ p ∈ (closure.node counterIndex).image.loads,
        SegmentPermissions counterMapped.mem (closure.node counterIndex).base p ∧
        SegmentBytes counterMapped.mem (closure.node counterIndex).base (closure.node counterIndex).file p :=
  map_node closure_valid fixture_placement (fun i => by
    rw [run_filesystem root_run]; exact files_present i) counter_run

private def leafPrep : State := beforeLoads counterMapped (closure.node leafIndex) (place leafIndex)
private def leafRx : State := fileMapped leafPrep leafFile leafBase 4096 5 0 true
private def leafMapped : State := closeState leafRx 3
private def leafEffects : List SyscallEffect :=
  prefixEffects counterMapped (closure.node leafIndex) (place leafIndex) ++
    [mapEffect leafFile leafBase 4096 5 0, mkEffect 0 [] []]

private theorem leaf_run : Run sha256 (mapNode .upstream (closure.node leafIndex) (place leafIndex))
    leafEffects counterMapped leafMapped := by
  have setupRun := prefix_run counterMapped (closure.node leafIndex) (place leafIndex)
    (path_read leafIndex (fun _ hk => (root_observations.1.same root_run (.inl (.inr hk))).trans
      (counter_observations.1.same counter_run (.inl (.inr hk)))))
    (fixture_path leafIndex).1 (fixture_path leafIndex).2 (files_present leafIndex)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (checked_fixture (closure_valid.parsed leafIndex) (closure_valid.checked leafIndex))
    leaf_sha256 (by decide) (by decide) (by decide) (by decide) (by decide)
  have rx := mapped_file_step (s := leafPrep) (file := leafFile) (hint := leafBase) (addr := leafBase)
    (len := 4096) (prot := 5) (fd := 3) (off := 0) true (name := leafImage.name)
    (by rfl) (files_present leafIndex) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  rw [upstream_map]
  change Run sha256 (prefixOps (closure.node leafIndex) (place leafIndex) ++
    [.syscall (.mmap leafBase 4096 5 18 3 0) leafBase, .syscall (.close 3) 0]) _ _ _
  exact run_append setupRun (.cons rx (.cons (close_step leafRx 3 (.file leafImage.name 1030) rfl) (.nil _)))

private theorem leaf_observations :
    Framed (cleared leafIndex fixtureFrame) leafEffects ∧
      ∀ p ∈ (closure.node leafIndex).image.loads,
        SegmentPermissions leafMapped.mem (closure.node leafIndex).base p ∧
        SegmentBytes leafMapped.mem (closure.node leafIndex).base (closure.node leafIndex).file p :=
  map_node closure_valid fixture_placement (fun i => by
    rw [run_filesystem counter_run, run_filesystem root_run]; exact files_present i) leaf_run

private theorem root_memory (a : Nat) (h : closure.InSpan closure.root a) :
    SameMemoryAt rootMapped.mem leafMapped.mem a :=
  (counter_observations.1.same counter_run (.inr ⟨closure.root, by decide, h⟩)).trans
    (leaf_observations.1.same leaf_run (.inr ⟨closure.root, by decide, h⟩))

private theorem counter_memory (a : Nat) (h : closure.InSpan counterIndex a) :
    SameMemoryAt counterMapped.mem leafMapped.mem a :=
  leaf_observations.1.same leaf_run (.inr ⟨counterIndex, by decide, h⟩)

private abbrev slotPh : Silmaril.Elf.Link.DynElf.Elf.Phdr := ⟨1, 6, 0, 4096, 0, 4096⟩
private abbrev counterPh : Silmaril.Elf.Link.DynElf.Elf.Phdr := ⟨1, 6, 4096, 8192, 24, 32⟩

private def rootBound : State := storeState leafMapped 0x601000 (leBytes counterBase 8)
private def rootFinished : State := locked rootBound 0x601000 4096

private def rootFinishEffects : List SyscallEffect :=
  [mkEffect 0 [(0x601000, leBytes counterBase 8)] [], lockEffect 0x601000 4096]

private theorem root_finish : Run sha256 (finishNode closure closure.root)
    rootFinishEffects leafMapped rootFinished := by
  have permitted : leafMapped.mem.Permitted .write (0x601000 : Word).toNat
      (leBytes counterBase 8).length := by
    rw [Memory.Permitted, Memory.checkSpan_iff, length_leBytes]
    refine ⟨by decide, by decide, ?_⟩
    intro k hk
    have h : closure.InSpan closure.root ((0x601000 : Word).toNat + k) := by
      change 0x600000 ≤ 0x601000 + k ∧ 0x601000 + k < 0x602000
      omega
    rw [(root_memory _ h).2 .write]
    have obs := (root_observations.2 slotPh (by decide +kernel)).1 (4096 + k) (by simp) (by change 4096 + k < 8192; omega)
    have h := obs.2.1
    change rootMapped.mem.permits .write (0x600000 + (4096 + k)) = true at h
    change rootMapped.mem.permits .write (0x601000 + k) = true
    rw [← Nat.add_assoc] at h
    exact h
  have store := store_step leafMapped 0x601000 (leBytes counterBase 8) permitted
  have protect := lock_step rootBound 0x601000 4096 (by decide) (by decide) (by decide) (by decide)
  change Run sha256 [.store 0x601000 (leBytes counterBase 8), .syscall (.mprotect 0x601000 4096 1) 0]
    rootFinishEffects leafMapped rootFinished
  exact Run.cons (mid := rootBound) store (Run.cons (mid := rootFinished) protect (Run.nil rootFinished))

private theorem counter_after_root (a : Nat) (h : closure.InSpan counterIndex a) :
    SameMemoryAt counterMapped.mem rootFinished.mem a := by
  have before := counter_memory a h
  have rootToEnd := run_frame root_finish a (fun e he => by
    change 0x500000 ≤ a ∧ a < 0x503000 at h
    simp only [rootFinishEffects, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact (within_store _ _).frame (by rw [length_leBytes]; decide) (.inl (by change a < 0x601000; omega))
    · exact (within_protect _ _ _).frame (by decide) (.inl (by change a < 0x601000; omega)))
  exact before.trans rootToEnd

private theorem counter_perm (access : Access) (a : Nat)
    (lower : 0x500000 ≤ a) (upper : a < 0x503000)
    (ph : Silmaril.Elf.Link.DynElf.Elf.Phdr) (member : ph ∈ counterImage.loads) (flags : ph.flags = 6)
    (low : ph.vaddr ≤ a - 0x500000) (high : a - 0x500000 < ph.vaddr + ph.memsz)
    (h : access = .read ∨ access = .write) : rootFinished.mem.permits access a = true := by
  have same := counter_after_root a (show closure.InSpan counterIndex a from ⟨lower, upper⟩)
  rw [same.2 access]
  have obs := (counter_observations.2 ph member).1 (a - 0x500000) low high
  have addr : counterBase.toNat + (a - 0x500000) = a := by change 0x500000 + _ = _; omega
  change counterMapped.mem.permits .read (counterBase.toNat + (a - 0x500000)) = true ∧
    counterMapped.mem.permits .write (counterBase.toNat + (a - 0x500000)) = (ph.flags == 6) ∧ _ at obs
  rw [addr, flags] at obs
  rcases h with rfl | rfl
  · exact obs.1
  · exact obs.2.1

private theorem counter_data_perm (access : Access) (addr : Word)
    (h : addr.toNat = 0x502008 ∨ addr.toNat = 0x502010)
    (acc : access = .read ∨ access = .write) :
    rootFinished.mem.Permitted access addr.toNat 8 := by
  rw [Memory.Permitted, Memory.checkSpan_iff]
  change addr.toNat < 2 ^ 64 ∧ addr.toNat + 8 ≤ 2 ^ 64 ∧ _
  refine ⟨by omega, by omega, fun k hk => ?_⟩
  exact counter_perm access _ (by omega) (by omega) counterPh (by decide +kernel) rfl
    (by change 8192 ≤ addr.toNat + k - 0x500000; omega)
    (by change addr.toNat + k - 0x500000 < 8224; omega) acc

private theorem counter_addend (addr old : Word) (k : Nat) (hk : k < (leBytes old 8).length)
    (h : (addr = 0x502008 ∧ old = 0x2000) ∨ (addr = 0x502010 ∧ old = 0x2008)) :
    fileByte (closure.node counterIndex).file counterPh (addr.toNat + k - 0x500000) =
      (leBytes old 8)[k] := by
  have small : k < 8 := by simpa only [length_leBytes] using hk
  have bytes1 (j : Fin 8) :
      fileByte counterFile counterPh (0x2008 + j.val) = (leBytes 0x2000 8)[j.val]'(by rw [length_leBytes]; exact j.isLt) := by
    have all : ∀ j : Fin 8, fileByte counterFile counterPh (0x2008 + j.val) =
        (leBytes 0x2000 8)[j.val]'(by rw [length_leBytes]; exact j.isLt) := by decide +kernel
    exact all j
  have bytes2 (j : Fin 8) :
      fileByte counterFile counterPh (0x2010 + j.val) = (leBytes 0x2008 8)[j.val]'(by rw [length_leBytes]; exact j.isLt) := by
    have all : ∀ j : Fin 8, fileByte counterFile counterPh (0x2010 + j.val) =
        (leBytes 0x2008 8)[j.val]'(by rw [length_leBytes]; exact j.isLt) := by decide +kernel
    exact all j
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have addrEq : (0x502008 : Word).toNat + k - 0x500000 = 0x2008 + k := by
      change 0x502008 + k - 0x500000 = 0x2008 + k
      omega
    rw [addrEq]
    exact bytes1 ⟨k, small⟩
  · have addrEq : (0x502010 : Word).toNat + k - 0x500000 = 0x2010 + k := by
      change 0x502010 + k - 0x500000 = 0x2010 + k
      omega
    rw [addrEq]
    exact bytes2 ⟨k, small⟩

private theorem counter_read (addr : Word) (old : Word)
    (h : (addr = 0x502008 ∧ old = 0x2000) ∨ (addr = 0x502010 ∧ old = 0x2008)) :
    rootFinished.mem.readBytes addr.toNat 8 = some (leBytes old 8) := by
  have address : addr.toNat = 0x502008 ∨ addr.toNat = 0x502010 := by
    rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact .inl rfl
    · exact .inr rfl
  rw [← length_leBytes old 8]
  apply Memory.readWith_eq
  · rw [length_leBytes]
    exact counter_data_perm .read addr address (.inl rfl)
  · intro k hk
    have hk' : k < 8 := by simpa using hk
    have a := counter_after_root (addr.toNat + k) (by
      change 0x500000 ≤ addr.toNat + k ∧ addr.toNat + k < 0x503000
      omega)
    rw [a.1]
    let v := addr.toNat + k - 0x500000
    have obs := (counter_observations.2 counterPh (by decide +kernel)).2 v
      (by change 8192 ≤ v; omega) (by change v < 8224; omega)
    have addrEq : counterBase.toNat + v = addr.toNat + k := by change 0x500000 + v = _; omega
    change counterMapped.mem.bytes.get? (counterBase.toNat + v) = _ at obs
    rw [addrEq] at obs
    rw [obs]
    exact congrArg (some : Byte → Option Byte) (counter_addend addr old k hk h)

private def firstRelocated (s : State) : State :=
  relocatedState s 0x502008 counterBase (leBytes 0x2000 8)

private def counterRelocated (s : State) : State :=
  relocatedState (firstRelocated s) 0x502010 counterBase (leBytes 0x2008 8)

private def counterBound (s : State) : State := storeState (counterRelocated s) 0x501000 (leBytes leafBase 8)
private def counterFinished (s : State) : State := locked (counterBound s) 0x501000 4096

private def relocationEffect (addr old : Word) : SyscallEffect :=
  mkEffect 0 [(addr, leBytes (BitVec.ofNat 64 (leValue (leBytes old 8)) + counterBase) 8)] []

private def counterFinishEffects : List SyscallEffect :=
  [relocationEffect 0x502008 0x2000, relocationEffect 0x502010 0x2008,
    mkEffect 0 [(0x501000, leBytes leafBase 8)] [], lockEffect 0x501000 4096]

private theorem counter_finish_at (s : State)
    (read1 : s.mem.readBytes 0x502008 8 = some (leBytes 0x2000 8))
    (read2 : s.mem.readBytes 0x502010 8 = some (leBytes 0x2008 8))
    (write1 : s.mem.Permitted .write 0x502008 8)
    (write2 : s.mem.Permitted .write 0x502010 8)
    (slotWritable : s.mem.Permitted .write 0x501000 (leBytes leafBase 8).length)
    (declined : mprotectReferenceRequest (counterBound s).model 0x501000 4096 1 = false)
    (access : accessOkbFor (counterBound s).model.addressSpace 0x501000 (pageRoundUp (uns (4096 : Word))) = true)
    (mapped : loaderPagesMapped (counterBound s).model.vmmaps 0x501000 (pageRoundUp (uns (4096 : Word))) = true)
    (budget : vmBackingWithinLimit (counterFinished s).model = true) :
    Run sha256 (finishNode closure counterIndex) counterFinishEffects s (counterFinished s) := by
  have first : Step sha256 (.relocate 0x502008 counterBase) s
      (relocationEffect 0x502008 0x2000) (firstRelocated s) :=
    relocate_step s 0x502008 counterBase (leBytes 0x2000 8) read1 write1
  let data := leBytes (BitVec.ofNat 64 (leValue (leBytes 0x2000 8)) + counterBase) 8
  have secondRead : (firstRelocated s).mem.readBytes 0x502010 8 = some (leBytes 0x2008 8) :=
    read_after_store s 0x502008 data 0x502010 8 (leBytes 0x2008 8) read2 (by rw [show data.length = 8 from length_leBytes _ _]; decide)
  have secondWrite : (firstRelocated s).mem.Permitted .write 0x502010 8 :=
    (store_perm s 0x502008 data .write 0x502010 8).2 write2
  have second : Step sha256 (.relocate 0x502010 counterBase) (firstRelocated s)
      (relocationEffect 0x502010 0x2008) (counterRelocated s) :=
    relocate_step (firstRelocated s) 0x502010 counterBase (leBytes 0x2008 8) secondRead secondWrite
  have perm : (counterRelocated s).mem.Permitted .write 0x501000 (leBytes leafBase 8).length := by
    simpa only [counterRelocated, firstRelocated, relocatedState, store_perm] using slotWritable
  have slot : Step sha256 (.store 0x501000 (leBytes leafBase 8)) (counterRelocated s)
      (mkEffect 0 [(0x501000, leBytes leafBase 8)] []) (counterBound s) :=
    store_step (counterRelocated s) 0x501000 (leBytes leafBase 8) perm
  have protect := lock_step (counterBound s) 0x501000 4096 declined access mapped budget
  change Run sha256 [.relocate 0x502008 counterBase, .relocate 0x502010 counterBase,
    .store 0x501000 (leBytes leafBase 8), .syscall (.mprotect 0x501000 4096 1) 0]
    counterFinishEffects s (counterFinished s)
  exact Run.cons (mid := firstRelocated s) first (Run.cons (mid := counterRelocated s) second
    (Run.cons (mid := counterBound s) slot (Run.cons (mid := counterFinished s) protect (Run.nil (counterFinished s)))))

private theorem counter_finish : Run sha256 (finishNode closure counterIndex)
    counterFinishEffects rootFinished (counterFinished rootFinished) := by
  have perm : rootFinished.mem.Permitted .write 0x501000 (leBytes leafBase 8).length := by
    rw [Memory.Permitted, Memory.checkSpan_iff, length_leBytes]
    exact ⟨by decide, by decide, fun k hk => counter_perm .write _ (by omega) (by omega)
      slotPh (by decide +kernel) rfl (by change 4096 ≤ 0x501000 + k - 0x500000; omega)
      (by change 0x501000 + k - 0x500000 < 8192; omega) (.inr rfl)⟩
  exact counter_finish_at rootFinished
    (counter_read 0x502008 0x2000 (.inl ⟨rfl, rfl⟩)) (counter_read 0x502010 0x2008 (.inr ⟨rfl, rfl⟩))
    (counter_data_perm .write 0x502008 (.inl rfl) (.inr rfl))
    (counter_data_perm .write 0x502010 (.inr rfl) (.inr rfl))
    perm (by decide) (by decide) (by decide) (by decide)

theorem exists_run :
    ∃ effects out, Run sha256 (plan .upstream closure upstreamOrder place) effects initial out := by
  have mapPass := run_append root_run (run_append counter_run leaf_run)
  have finishPass := run_append root_finish counter_finish
  have trace := run_append mapPass finishPass
  have leafFinish : finishNode closure leafIndex = [] := rfl
  simp only [plan, upstreamOrder, List.flatMap_cons, List.flatMap_nil, leafFinish, List.append_nil]
  exact ⟨(rootEffects ++ (counterEffects ++ leafEffects)) ++ (rootFinishEffects ++ counterFinishEffects),
    counterFinished rootFinished, trace⟩

end Silmaril.Proofs.Elf.Link.Storeld.SysLoader.Example
