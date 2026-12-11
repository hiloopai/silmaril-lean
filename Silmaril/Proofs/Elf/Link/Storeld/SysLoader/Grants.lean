module

public import Silmaril.Process.LPS.LoaderMm.Defs
public import Silmaril.Process.LPS.Sys.FsMeta.Stat
public import Silmaril.Process.LPS.Sys.Kernel
import Silmaril.Process.LPS.MonadIff

/-! Success rules used to construct syscall traces. -/

@[expose] public section
set_option autoImplicit false

namespace Silmaril.Proofs.Elf.Link.Storeld.SysLoader

open Silmaril.Process.LPS
open Sys

theorem bind_ok {α β : Type} {s : Sys α} {k : α → Sys β}
    {i : SyscallInput} {m mid next : Model} {a : α} {b : β}
    (first : s i m (.ok a mid [])) (rest : k a i mid (.ok b next [])) :
    (s >>= k) i m (.ok b next []) :=
  ⟨a, mid, [], [], first, rest, rfl⟩

theorem open_grant (i : SyscallInput) (m : Model) (pathAddr flags fd : Word)
    (path : Fs.Path) (bs : List Byte)
    (recognized : openatStorePath i AT_FDCWD32 pathAddr flags = some path)
    (file : Fs.lookup m.fsys.image path = some bs)
    (lowest : fdLookup m.fds fd = none ∧ fd = allocFd m.fds) :
    openatStoreSpec AT_FDCWD32 pathAddr flags i m
      (.ok ((mkEffect fd [] []).withCopyins [(pathAddr, cstrAccessLenAux i.mem pathAddr pathMax)])
        (m.withFds (fdInsert m.fds fd (.file path 0))) []) := by
  simp only [openatStoreSpec, recognized, recordCopyins, openatStoreBody, file]
  apply bind_ok (a := mkEffect fd [] [])
  · exact Or.inr (bind_ok ⟨fd, lowest, rfl⟩ (bind_ok rfl rfl))
  · rfl

theorem file_map_grant (i : SyscallInput) (m : Model) (hint len prot fd off addr : Word)
    (fixed : Bool) (path : Fs.Path) (pos : Word) (bs : List Byte)
    (desc : fdLookup m.fds (fd32 fd) = some (.file path pos))
    (file : Fs.lookup m.fsys.image path = some bs)
    (nonempty : wIs0 len = false)
    (alignment : mmapOffAlignedB off = true)
    (hintOk : if fixed then mmapOffAlignedB hint = true else wIs0 hint = true)
    (protOk : uns prot ≤ PROT_READ + PROT_WRITE + PROT_EXEC)
    (bounds : loaderMapBounds m addr (pageRoundUp (uns len)))
    (place : let n := zw (pageRoundUp (uns len))
      if fixed then addr = hint ∧ regionFree m.vmmaps.reserved addr n = true
      else regionFree (m.vmmaps.reserved ++ m.vmmaps.maps) addr n = true)
    (budget : vmBackingWithinLimit (loaderMapNext m addr (zw (pageRoundUp (uns len))) prot fixed) = true) :
    let nZ := pageRoundUp (uns len)
    let flags := zw (MAP_PRIVATE + if fixed then MAP_FIXED else 0)
    mmapLoaderSpec hint len prot flags fd off i m
      (.ok (loaderMapEffect addr (zw nZ) prot ((bs.drop off.toNat).take nZ.toNat))
        (loaderMapNext m addr (zw nZ) prot fixed) []) := by
  have lengthFits : pageRoundUp (uns len) < twoPow64 := bounds.2.1
  have noBadProt : ¬ PROT_READ + PROT_WRITE + PROT_EXEC < uns prot := by omega
  cases fixed
  · have isFile : mmapAnonB (zw MAP_PRIVATE) = false := by decide
    have isFixed : flagSet MAP_PRIVATE MAP_FIXED = false := by decide
    have flags : uns (zw MAP_PRIVATE) = MAP_PRIVATE := by decide
    have hRef : mmapReferenceRequest len prot (zw MAP_PRIVATE) off = false := by
      simp [mmapReferenceRequest, alignment, isFile]
    simp only [Bool.false_eq_true, ite_false, Int.add_zero, mmapLoaderSpec, hRef,
      mmapLoaderExtension]
    rw [bind_getModel_iff]
    simp [noBadProt, flags, isFixed, desc, file, loaderMap, nonempty, lengthFits]
    rw [hintOk]
    simp only [Bool.true_eq_false, ite_false]
    exact Or.inr (bind_ok ⟨addr, ⟨bounds, place, budget⟩, rfl⟩ (bind_ok rfl rfl))
  · have isFile : mmapAnonB (zw (MAP_PRIVATE + MAP_FIXED)) = false := by decide
    have isFixed : flagSet (uns (zw (MAP_PRIVATE + MAP_FIXED))) MAP_FIXED = true := by decide
    have flags : uns (zw (MAP_PRIVATE + MAP_FIXED)) = MAP_PRIVATE + MAP_FIXED := by decide
    simp only [ite_true] at hintOk place
    have hRef : mmapReferenceRequest len prot (zw (MAP_PRIVATE + MAP_FIXED)) off = false := by
      simp [mmapReferenceRequest, alignment, isFile]
    simp only [ite_true, mmapLoaderSpec, hRef, Bool.false_eq_true, ite_false, mmapLoaderExtension]
    rw [bind_getModel_iff]
    simp [noBadProt, isFixed, desc, file, loaderMap, nonempty, hintOk, lengthFits]
    exact Or.inr (bind_ok ⟨addr, ⟨bounds, place, budget⟩, rfl⟩ (bind_ok rfl rfl))


theorem protect_grant (i : SyscallInput) (m : Model) (a len prot : Word)
    (declined : mprotectReferenceRequest m a len prot = false)
    (protOk : uns prot ≤ PROT_READ + PROT_WRITE + PROT_EXEC)
    (access : accessOkbFor m.addressSpace a (pageRoundUp (uns len)) = true)
    (mapped : loaderPagesMapped m.vmmaps a (pageRoundUp (uns len)) = true)
    (budget : vmBackingWithinLimit (loaderProtectNext m a (zw (pageRoundUp (uns len))) prot) = true) :
    let n := zw (pageRoundUp (uns len))
    mprotectLoaderSpec a len prot i m
      (.ok (loaderProtectEffect a n prot) (loaderProtectNext m a n prot) []) := by
  have noBadProt : ¬ PROT_READ + PROT_WRITE + PROT_EXEC < uns prot := by omega
  simp only [mprotectLoaderSpec, declined, Bool.false_eq_true, ite_false, mprotectLoaderExtension,
    noBadProt, access, mapped, Bool.and_self, Bool.not_true, budget, ite_true]
  exact Or.inr (bind_ok rfl rfl)

theorem reserve_grant (i : SyscallInput) (m : Model) (addr len : Word)
    (nonempty : wIs0 len = false)
    (chosen : let nZ := pageRoundUp (uns len)
      uns addr % pageSize = 0 ∧ 0 < uns addr ∧ uns addr + nZ ≤ allocTop m.vmmaps ∧
        regionFree (m.vmmaps.reserved ++ m.vmmaps.maps) addr (zw nZ) = true) :
    let n := zw (pageRoundUp (uns len))
    mmapLoaderSpec 0 len 0 34 mmapFdNone 0 i m
      (.ok { ret := addr, zeros := [], writes := [], unmaps := [(addr, n)] }
        (m.withVmmaps { m.vmmaps with
          maps := (addr, n) :: m.vmmaps.maps
          noaccess := (addr, n) :: m.vmmaps.noaccess }) []) := by
  have ref : mmapReferenceRequest len 0 34 0 = true := by
    have ok : mmapOffAlignedB 0 = true := by decide
    have anon : mmapAnonB 34 = true := by decide
    have none : mmapNoaccessB 0 34 0 = true := by decide
    simp only [mmapReferenceRequest, ok, anon, none, Bool.not_true, Bool.true_and,
      Bool.or_true, Bool.true_or]
  have al : mmapOffAlignedB 0 = true := by decide
  have an : mmapAnonB 34 = true := by decide
  have rw : mmapModeledB 0 34 0 = false := by decide
  have np : mmapNoaccessB 0 34 0 = true := by decide
  have nr : mmapNoreserveB 34 = false := by decide
  simp only [mmapLoaderSpec, ref, ite_true, mmapSpec, al, Bool.not_true, Bool.false_eq_true,
    ite_false, an, nonempty, rw, np, withMmapBacking, nr]
  apply Or.inr
  rw [bind_getModel_iff]
  exact bind_ok ⟨addr, chosen, rfl⟩ (bind_ok rfl rfl)

theorem stat_grant (i : SyscallInput) (m : Model) (fd buf : Word) (path : Fs.Path)
    (pos : Word) (data old bs : List Byte)
    (desc : fdLookup m.fds fd = some (.file path pos)) (file : Fs.lookup m.fs path = some data)
    (access : accessOkbX86 buf STAT_SIZE_X86 = true)
    (backed : readBytesMap i.wmem buf (zw STAT_SIZE_X86) = some old)
    (pin : statpinLookup m.statpins path = none)
    (wf : statBufWfX86 bs = true) (size : statSizeOkX86 data.length bs = true) :
    fstatSpecX86 fd buf i m (.ok (mkEffect 0 [(buf, bs)] []) (m.withStatpin path bs) []) := by
  simp only [fstatSpecX86, fstatSpecAt, bind_getModel_iff, desc]
  unfold fstatFileSpecAt
  rw [bind_input_iff, bind_getModel_iff, file]
  have access' : statAbiX86.accessOk buf statAbiX86.size = true := access
  have backed' : readBytesMap i.wmem buf (zw statAbiX86.size) = some old := backed
  simp only [access', Bool.not_true, Bool.false_eq_true, ite_false, backed', pin]
  exact bind_ok ⟨bs, ⟨wf, size⟩, rfl⟩ (bind_ok rfl rfl)

theorem unmap_grant (i : SyscallInput) (m : Model) (a len : Word)
    (aligned : uns a % pageSize = 0) (nonempty : wIs0 len = false)
    (bound : uns a + pageRoundUp (uns len) ≤ taskSizeMaxX86)
    (mapped : mapHas m.vmmaps.maps a (zw (pageRoundUp (uns len))) = true) :
    let n := zw (pageRoundUp (uns len))
    let next := m.withVmmaps { m.vmmaps with
      maps := mapRemove m.vmmaps.maps a
      noaccess := mapsSubtract m.vmmaps.noaccess (uns a) (uns a + uns n) }
    munmapSpecX86 a len i m (.ok { ret := 0, writes := [], zeros := [], unmaps := [(a, n)] }
      (vmForgetRange (uns a) (uns a + uns n) next) []) := by
  have nb : ¬ taskSizeMaxX86 < uns a + pageRoundUp (uns len) := by omega
  simp only [munmapSpecX86, munmapSpecWith, aligned, ne_eq, not_true_eq_false, decide_false,
    Bool.false_or, nonempty, Bool.false_eq_true, ite_false]
  apply bind_ok (a := m.vmmaps) rfl
  simp only [nb, ite_false, mapped, ite_true]
  exact bind_ok rfl (bind_ok rfl rfl)

theorem close_grant (i : SyscallInput) (m : Model) (fd : Word) (entry : FdEntry)
    (opened : fdLookup m.fds fd = some entry) :
    closeSpec fd i m (.ok (mkEffect 0 [] []) (m.withFds (fdRemove m.fds fd)) []) := by
  rw [closeSpec, bind_getModel_iff, opened]
  exact bind_ok rfl rfl

end Silmaril.Proofs.Elf.Link.Storeld.SysLoader
