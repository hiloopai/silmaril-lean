module

public import Silmaril.Process.LPS.Sys.MmExt
public import Silmaril.Process.LPS.Sys.FsIo.Open

/-! Opt-in private mappings and read-only absolute-path opens for ELF loaders.
The new branches run only where the reference syscall declines. -/

@[expose] public section
set_option autoImplicit false

namespace Silmaril.Process.LPS

open Sys

def PROT_EXEC : Int := 4

def loaderProt (addr len prot : Word) : MemProt :=
  ⟨addr, len, flagSet (uns prot) PROT_READ, flagSet (uns prot) PROT_WRITE,
    flagSet (uns prot) PROT_EXEC⟩

/-- The reference answers this request before any file-backed branch. -/
def mmapReferenceRequest (len prot flags off : Word) : Bool :=
  !mmapOffAlignedB off ||
    (mmapAnonB flags && (wIs0 len || mmapModeledB prot flags off ||
      mmapNoaccessB prot flags off || mmapFixedNoaccessB prot flags off ||
      mmapFixedRwB prot flags off || mmapNoreplaceNoaccessB prot flags off ||
      mmapNoreplaceRwB prot flags off))

def loaderMapBounds (m : Model) (a : Word) (n : Int) : Prop :=
  0 < n ∧ n < twoPow64 ∧ 0 < uns a ∧ uns a % pageSize = 0 ∧
    uns a + n ≤ min (allocTop m.vmmaps) m.addressSpace.taskSize ∧ uns a + n < twoPow64

instance (m : Model) (a : Word) (n : Int) : Decidable (loaderMapBounds m a n) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

def loaderMapNext (m : Model) (a n prot : Word) (fixed : Bool) : Model :=
  let h := m.vmmaps
  let lo := uns a
  let hi := lo + uns n
  let maps := if fixed then mapsSubtract h.maps lo hi else h.maps
  let clear := if fixed then mapsSubtract h.noaccess lo hi else h.noaccess
  let noaccess := if wIs0 prot then (a, n) :: clear else clear
  let next := m.withVmmaps { h with maps := (a, n) :: maps, noaccess := noaccess }
  if fixed then vmForgetRange lo hi next else next

def loaderMapEffect (a n prot : Word) (data : List Byte) : SyscallEffect :=
  { ret := a, zeros := [(a, n)], writes := if data.isEmpty then [] else [(a, data)],
    protects := [loaderProt a n prot] }

/-- Allocate any eligible free interval for a null hint, or replace exactly the
requested interval for a fixed mapping. Reserved ranges belong to the initial
process layout and cannot be replaced in this model. -/
def loaderMap (m : Model) (addr len prot : Word) (fixed : Bool) (data : List Byte) :
    Sys SyscallEffect :=
  let nZ := pageRoundUp (uns len)
  let n := zw nZ
  if wIs0 len then errRet EINVAL
  else if fixed && !mmapOffAlignedB addr then errRet EINVAL
  else if !(decide (nZ < twoPow64)) then errRet ENOMEM
  else if !fixed && !wIs0 addr then unmodeled
  else Sys.alt mmapRefused do
    let a ← Sys.choose fun a =>
      loaderMapBounds m a nZ ∧
        (if fixed then a = addr ∧ regionFree m.vmmaps.reserved a n = true
         else regionFree (m.vmmaps.reserved ++ m.vmmaps.maps) a n = true) ∧
        vmBackingWithinLimit (loaderMapNext m a n prot fixed) = true
    modify fun _ => loaderMapNext m a n prot fixed
    Sys.pure (loaderMapEffect a n prot data)

def mmapLoaderExtension (addr len prot flags fd off : Word) : Sys SyscallEffect := do
  let m ← getModel
  let fixed := flagSet (uns flags) MAP_FIXED
  let privateFlags := MAP_PRIVATE + (if fixed then MAP_FIXED else 0)
  if PROT_READ + PROT_WRITE + PROT_EXEC < uns prot then unmodeled
  else if uns flags = privateFlags then
    match fdLookup m.fds (fd32 fd) with
    | none => errRet EBADF
    | some (.file path _) | some (.fileRW path _) =>
      match Fs.lookup m.fsys.image path with
      | none => unmodeled
      | some bs =>
        loaderMap m addr len prot fixed
          ((bs.drop off.toNat).take (pageRoundUp (uns len)).toNat)
    | _ => unmodeled
  else if uns flags = privateFlags + MAP_ANONYMOUS ∧ wIs0 off then
    loaderMap m addr len prot fixed []
  else unmodeled

/-- File bytes are copied through the full rounded page range. The reference
zero-fill supplies padding after EOF; private writes affect process memory only. -/
def mmapLoaderSpec (addr len prot flags fd off : Word) : Sys SyscallEffect :=
  if mmapReferenceRequest len prot flags off then mmapSpec addr len prot flags fd off
  else mmapLoaderExtension addr len prot flags fd off

/-- The rounded request is covered when subtracting its VMAs leaves no gaps.
Consecutive VMAs may cover the range together. -/
def loaderPagesMapped (h : VmMaps) (addr : Word) (nZ : Int) : Bool :=
  (mapsSubtractAll [(addr, zw nZ)] h.maps).isEmpty

def mprotectReferenceRequest (m : Model) (addr len prot : Word) : Bool :=
  let n := zw (pageRoundUp (uns len))
  mprotectGrowsConflictB prot || !mmapOffAlignedB addr || wIs0 len ||
    decide (twoPow64 ≤ uns addr + pageRoundUp (uns len)) ||
    (mprotectModeledB prot && mapContains m.vmmaps.maps addr n &&
      (mapContains m.vmmaps.noaccess addr n || regionFree m.vmmaps.noaccess addr n))

def loaderProtectNext (m : Model) (addr n prot : Word) : Model :=
  let next := mprotectModelNext m addr n
  if wIs0 prot then
    next.withVmmaps { next.vmmaps with noaccess := (addr, n) :: next.vmmaps.noaccess }
  else next

def loaderProtectEffect (addr n prot : Word) : SyscallEffect :=
  { ret := 0, zeros := [], writes := [], protects := [loaderProt addr n prot] }

def mprotectLoaderExtension (m : Model) (addr len prot : Word) : Sys SyscallEffect :=
  let nZ := pageRoundUp (uns len)
  let n := zw nZ
  if PROT_READ + PROT_WRITE + PROT_EXEC < uns prot then unmodeled
  else if !(accessOkbFor m.addressSpace addr nZ && loaderPagesMapped m.vmmaps addr nZ) then
    errRet ENOMEM
  else
    let next := loaderProtectNext m addr n prot
    if vmBackingWithinLimit next then Sys.alt (errRet ENOMEM) do
      modify fun _ => next
      Sys.pure (loaderProtectEffect addr n prot)
    else errRet ENOMEM

/-- The added successful cases update the permission ledger and emit no byte
writes. Single-VMA RW requests in the reference domain retain the reference's
existing behavior, which assumes an RW or unbacked anonymous mapping. -/
def mprotectLoaderSpec (addr len prot : Word) : Sys SyscallEffect :=
  fun i m o => if mprotectReferenceRequest m addr len prot then mprotectSpec addr len prot i m o
    else mprotectLoaderExtension m addr len prot i m o

/-- Check components split at slashes. The current component is accumulated
in reverse, which leaves the two forbidden dot components unchanged. -/
def normalizedComponents : Fs.Path → Fs.Path → Bool
  | [], part => allowed part
  | b :: rest, part =>
    if b == Fs.slashByte then allowed part && normalizedComponents rest []
    else normalizedComponents rest (b :: part)
where
  allowed (part : Fs.Path) : Bool :=
    !part.isEmpty && !Fs.pathEqb part dotPath && !Fs.pathEqb part dotdotPath

/-- A canonical absolute path with at least one nonempty component. -/
def normalizedAbsolutePath : Fs.Path → Bool
  | [] => false
  | slash :: rest => slash == Fs.slashByte && normalizedComponents rest []

/-- These are the only absolute path families reached by the reference. -/
def referenceAbsolutePath (p : Fs.Path) : Bool :=
  Fs.pathEqb p localtimePath || Fs.pathEqb p devnullPath || Fs.pathEqb p urandomPath ||
    (tmpName p).isSome

def openatStoreBody (p : Fs.Path) (m : Model) : Sys SyscallEffect :=
  match Fs.lookup m.fsys.image p with
  | some _ => openResultSpec m fun fd m' => m'.withFds (fdInsert m.fds fd (.file p 0))
  | none =>
    if fsUnder m.fsys.image p then
      openResultSpec m fun fd m' => m'.withFds (fdInsert m.fds fd .dir)
    else errRet ENOENT

def openatStorePath (i : SyscallInput) (dirfd pathp flags : Word) : Option Fs.Path :=
  match readCstr i.mem pathp with
  | .ok p =>
    if fd32 dirfd == AT_FDCWD32 && openResidue flags == 0 &&
        normalizedAbsolutePath p && !referenceAbsolutePath p then some p else none
  | _ => none

/-- Open a regular store file or an implied directory read-only, using the
reference allocation and injected-failure policy. -/
def openatStoreSpec (dirfd pathp flags : Word) : Sys SyscallEffect :=
  fun i m o =>
    match openatStorePath i dirfd pathp flags with
    | none => openatSpec dirfd pathp flags i m o
    | some p =>
      recordCopyins [(pathp, cstrAccessLenAux i.mem pathp pathMax)] (openatStoreBody p m) i m o

end Silmaril.Process.LPS
