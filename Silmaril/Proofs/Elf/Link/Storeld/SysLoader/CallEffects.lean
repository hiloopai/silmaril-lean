module

public import Silmaril.Elf.Link.Storeld.SysLoader.Defs
import Silmaril.Process.LPS.MonadIff

/-! Invert the successful syscall outcomes used by the loader plans. -/

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 8192

namespace Silmaril.Proofs.Elf.Link.Storeld.SysLoader

open Silmaril.Elf.Link.Storeld.SysLoader
open Silmaril.Process.LPS
open Sys

private theorem denied {i : SyscallInput} {m next : Model} {e : SyscallEffect} {ev : List Event}
    {err : Int} (negative : (errnoRet err).toInt < 0) (ok : errRet err i m (.ok e next ev))
    (success : e.ret.toInt ≥ 0) : False := by
  change Outcome.ok e next ev = .ok (mkEffect (errnoRet err) [] []) m [] at ok
  cases ok
  exact (not_le_of_gt negative) success

private theorem refused {i : SyscallInput} {m next : Model} {e : SyscallEffect} {ev : List Event}
    {errs : List Int} (negative : ∀ err ∈ errs, (errnoRet err).toInt < 0)
    (ok : (errnoFrom errs >>= errRet) i m (.ok e next ev))
    (success : e.ret.toInt ≥ 0) : False := by
  obtain ⟨err, mid, _, _, choose, result, _⟩ := ok
  obtain ⟨_, member, eq⟩ := choose
  cases eq
  exact denied (negative _ member) result success

private theorem mmap_refused {i : SyscallInput} {m next : Model} {e : SyscallEffect}
    {ev : List Event} (ok : mmapRefused i m (.ok e next ev)) (success : e.ret.toInt ≥ 0) : False :=
  refused (by intro err h; have : err = ENOMEM := by simpa [mmapErrnos] using h
              subst err; decide) ok success

private theorem opened_result {i : SyscallInput} {m next : Model} {e : SyscallEffect} {ev : List Event}
    (entry : FdEntry) (ok : openResultSpec m (fun fd s => s.withFds (fdInsert m.fds fd entry))
      i m (.ok e next ev)) (success : e.ret.toInt ≥ 0) :
    e = mkEffect e.ret [] [] ∧ next = m.withFds (fdInsert m.fds e.ret entry) ∧ e.ret = allocFd m.fds := by
  change _ ∨ _ at ok
  rcases ok with failure | grant
  · exact (refused (by
      intro err h
      simp [openatErrnos] at h
      rcases h with rfl | rfl | rfl | rfl <;> decide) failure success).elim
  · obtain ⟨fd, _, _, _, chosen, tail, _⟩ := grant
    obtain ⟨_, ⟨_, allocated⟩, eq⟩ := chosen
    cases eq
    obtain ⟨_, _, _, _, modified, returned, _⟩ := tail
    cases modified
    cases returned
    exact ⟨rfl, rfl, allocated⟩

private theorem opened_reference_read {i : SyscallInput} {m next : Model} {e : SyscallEffect} {ev : List Event}
    {path : Fs.Path} {bs : List Byte} (file : Fs.lookup m.fs path = some bs)
    (ok : openatReadSpec path m i m (.ok e next ev)) (success : e.ret.toInt ≥ 0) :
    ∃ entry, (entry = .file path 0 ∨ entry = .dir) ∧
      e = mkEffect e.ret [] [] ∧ next = m.withFds (fdInsert m.fds e.ret entry) ∧ e.ret = allocFd m.fds := by
  unfold openatReadSpec at ok
  split at ok
  · exact ⟨.dir, .inr rfl, opened_result .dir ok success⟩
  · simp only [file] at ok
    exact ⟨.file path 0, .inl rfl, opened_result (.file path 0) ok success⟩

private theorem opened_reference_path {i : SyscallInput} {m next : Model} {e : SyscallEffect} {ev : List Event}
    {path : Fs.Path} {bs : List Byte} {flags : Word} (file : Fs.lookup m.fs path = some bs)
    (residue : openResidue flags = 0) (ok : openatResolvedSpec path flags m i m (.ok e next ev))
    (success : e.ret.toInt ≥ 0) :
    ∃ entry, (entry = .file path 0 ∨ entry = .dir) ∧
      e = mkEffect e.ret [] [] ∧ next = m.withFds (fdInsert m.fds e.ret entry) ∧ e.ret = allocFd m.fds := by
  unfold openatResolvedSpec at ok
  split at ok
  · unfold openatSepSpec at ok
    split at ok
    · rename_i eq
      have h : path = localtimePath := beq_iff_eq.mp eq
      subst path
      simp only [openatLocaltimeSpec, file] at ok
      cases ok
    split at ok
    · rename_i eq
      have h : path = devnullPath := beq_iff_eq.mp eq
      subst path
      simp only [openatDevnullSpec, file] at ok
      cases ok
    split at ok
    · rename_i eq
      have h : path = urandomPath := beq_iff_eq.mp eq
      subst path
      simp only [openatUrandomSpec, file] at ok
      cases ok
    cases ht : tmpName path with
    | none => simp only [ht] at ok; cases ok
    | some n =>
      simp only [ht, openatTmpSpec, residue, beq_self_eq_true, ite_true] at ok
      split at ok
      · cases ok
      split at ok
      · cases ok
      · simp only [file] at ok
        exact opened_reference_read file ok success
  · simp only [residue, beq_self_eq_true, ite_true] at ok
    exact opened_reference_read file ok success

/-- The read-only open on the checked pathname installs a descriptor for that
file, except that the reference interprets dot and dot-dot as directories. -/
theorem opened_path {i : SyscallInput} {m next : Model} {e : SyscallEffect} {ev : List Event}
    {pathAddr : Word} {path : Fs.Path} {bs : List Byte} (cloexec : Bool)
    (read : readCstr i.mem pathAddr = .ok path)
    (file : Fs.lookup m.fsys.image path = some bs)
    (ok : openatStoreSpec AT_FDCWD32 pathAddr (if cloexec then zw O_CLOEXEC else 0) i m (.ok e next ev))
    (success : e.ret.toInt ≥ 0) :
    ∃ entry, (entry = .file path 0 ∨ entry = .dir) ∧
      e = (mkEffect e.ret [] []).withCopyins [(pathAddr, cstrAccessLenAux i.mem pathAddr pathMax)] ∧
      next = m.withFds (fdInsert m.fds e.ret entry) ∧ e.ret = allocFd m.fds := by
  let flags := if cloexec then zw O_CLOEXEC else 0
  have residue : openResidue flags = 0 := by cases cloexec <;> decide
  have mode : modeledOpenFlags flags = true := by
    unfold modeledOpenFlags
    rw [residue]
    rfl
  change openatStoreSpec AT_FDCWD32 pathAddr flags i m (.ok e next ev) at ok
  unfold openatStoreSpec at ok
  cases store : openatStorePath i AT_FDCWD32 pathAddr flags with
  | some p =>
    have eq : p = path := by
      simp only [openatStorePath, read] at store
      split at store
      · exact (Option.some.inj store).symm
      · contradiction
    subst p
    simp only [store, recordCopyins, openatStoreBody, file] at ok
    obtain ⟨raw, mid, _, _, granted, result, _⟩ := ok
    unfold Sys.pure at result
    cases result
    obtain ⟨effect, model, fd⟩ := opened_result (.file path 0) granted success
    exact ⟨.file path 0, .inl rfl, by rw [effect]; rfl, model, fd⟩
  | none =>
    simp only [store, openatSpec, bind_input_iff, recordCopyins] at ok
    obtain ⟨raw, mid, _, _, granted, result, _⟩ := ok
    unfold Sys.pure at result
    cases result
    have nonneg : raw.ret.toInt ≥ 0 := success
    simp only [openatCoreSpec, bind_input_iff, bind_getModel_iff, mode, Bool.not_true,
      Bool.false_eq_true, ite_false, openatBodySpec, read, beq_self_eq_true] at granted
    split at granted
    · exact (denied (by decide) granted nonneg).elim
    · obtain ⟨entry, kind, effect, model, fd⟩ := opened_reference_path file residue granted nonneg
      exact ⟨entry, kind, by rw [effect]; rfl, model, fd⟩

theorem directory_fstat_unmodeled {i : SyscallInput} {m next : Model} {e : SyscallEffect} {ev : List Event}
    {fd buf : Word} (desc : fdLookup m.fds fd = some .dir)
    (ok : fstatSpecX86 fd buf i m (.ok e next ev)) : False := by
  simp only [fstatSpecX86, fstatSpecAt, bind_getModel_iff, desc] at ok
  cases ok

theorem directory_seek_unmodeled {i : SyscallInput} {m next : Model} {e : SyscallEffect} {ev : List Event}
    {fd : Word} (desc : fdLookup m.fds fd = some .dir)
    (ok : lseekSpec fd 0 (zw SEEK_END) i m (.ok e next ev)) : False := by
  have whence : ¬ SEEK_MAX < uns (zw SEEK_END) := by decide
  simp only [lseekSpec, bind_getModel_iff, desc, whence, ite_false] at ok
  cases ok

theorem store_path {i : SyscallInput} {addr : Word} {path : Fs.Path} (cloexec : Bool)
    (read : readCstr i.mem addr = .ok path)
    (normal : normalizedAbsolutePath path = true) (nonreference : referenceAbsolutePath path = false) :
    openatStorePath i AT_FDCWD32 addr (if cloexec then zw O_CLOEXEC else 0) = some path := by
  have fd : (fd32 AT_FDCWD32 == AT_FDCWD32) = true := by decide
  have flags : (openResidue (if cloexec then zw O_CLOEXEC else 0) == 0) = true := by
    cases cloexec <;> decide
  simp only [openatStorePath, read, fd, flags, normal, nonreference, Bool.not_false,
    Bool.and_self, ite_true]

theorem loaderMap_result {i : SyscallInput} {m next : Model} {e : SyscallEffect} {ev : List Event}
    {addr len prot : Word} {fixed : Bool} {data : List Byte}
    (ok : loaderMap m addr len prot fixed data i m (.ok e next ev))
    (success : e.ret.toInt ≥ 0) :
    let n := pageRoundUp (uns len)
    loaderMapBounds m e.ret n ∧ (fixed = true → e.ret = addr) ∧
      e = loaderMapEffect e.ret (zw n) prot data ∧
      next = loaderMapNext m e.ret (zw n) prot fixed := by
  unfold loaderMap at ok
  split at ok
  · exact (denied (by decide) ok success).elim
  split at ok
  · exact (denied (by decide) ok success).elim
  split at ok
  · exact (denied (by decide) ok success).elim
  split at ok
  · cases ok
  rcases ok with refusal | grant
  · exact (mmap_refused refusal success).elim
  obtain ⟨a, before, _, _, chosen, rest, _⟩ := grant
  obtain ⟨_, ⟨bounds, place, _⟩, eq⟩ := chosen
  cases eq
  obtain ⟨_, _, _, _, changed, pure, _⟩ := rest
  cases changed
  cases pure
  exact ⟨bounds, fun hf => by subst fixed; exact place.1, rfl, rfl⟩

theorem file_mapping {i : SyscallInput} {m next : Model} {e : SyscallEffect} {ev : List Event}
    {hint len prot fd off : Word} (fixed : Bool) {path : Fs.Path} {pos : Word} {bs : List Byte}
    (desc : fdLookup m.fds (fd32 fd) = some (.file path pos))
    (file : Fs.lookup m.fsys.image path = some bs)
    (ok : mmapLoaderSpec hint len prot (zw (MAP_PRIVATE + if fixed then MAP_FIXED else 0)) fd off
      i m (.ok e next ev)) (success : e.ret.toInt ≥ 0) :
    let n := pageRoundUp (uns len)
    loaderMapBounds m e.ret n ∧ (fixed = true → e.ret = hint) ∧
      e = loaderMapEffect e.ret (zw n) prot ((bs.drop off.toNat).take n.toNat) ∧
      next = loaderMapNext m e.ret (zw n) prot fixed := by
  have aligned : mmapOffAlignedB off = true := by
    cases h : mmapOffAlignedB off
    · have ref : mmapReferenceRequest len prot (zw (MAP_PRIVATE + if fixed then MAP_FIXED else 0)) off = true := by
        simp [mmapReferenceRequest, h]
      simp only [mmapLoaderSpec, ref, ite_true] at ok
      unfold mmapSpec at ok
      simp only [h, Bool.not_false, ite_true] at ok
      by_cases fits : mmapPglenOkB len = true
      · simp only [fits, ite_true] at ok
        exact (denied (by decide) ok success).elim
      · simp only [fits] at ok
        cases ok
    · rfl
  have anon : mmapAnonB (zw (MAP_PRIVATE + if fixed then MAP_FIXED else 0)) = false := by
    cases fixed <;> decide
  have isFixed : flagSet (uns (zw (MAP_PRIVATE + if fixed then MAP_FIXED else 0))) MAP_FIXED = fixed := by
    cases fixed <;> decide
  have flagWord : uns (zw (MAP_PRIVATE + if fixed then MAP_FIXED else 0)) =
      MAP_PRIVATE + (if fixed then MAP_FIXED else 0) := by cases fixed <;> decide
  have ref : mmapReferenceRequest len prot (zw (MAP_PRIVATE + if fixed then MAP_FIXED else 0)) off = false := by
    simp [mmapReferenceRequest, aligned, anon]
  simp only [mmapLoaderSpec, ref, Bool.false_eq_true, ite_false] at ok
  unfold mmapLoaderExtension at ok
  rw [bind_getModel_iff] at ok
  rw [isFixed, flagWord] at ok
  by_cases protOk : PROT_READ + PROT_WRITE + PROT_EXEC < uns prot
  · simp only [protOk, ite_true] at ok
    cases ok
  · simp only [protOk, ite_false, ite_true, desc, file] at ok
    exact loaderMap_result ok success

theorem protection {i : SyscallInput} {m next : Model} {e : SyscallEffect} {ev : List Event}
    {a len : Word} (aligned : mmapOffAlignedB a = true) (nonempty : wIs0 len = false)
    (ok : mprotectLoaderSpec a len (zw PROT_READ) i m (.ok e next ev))
    (success : e.ret.toInt ≥ 0) :
    e = loaderProtectEffect a (zw (pageRoundUp (uns len))) (zw PROT_READ) := by
  have conflict : mprotectGrowsConflictB (zw PROT_READ) = false := by decide
  have mode : mprotectModeledB (zw PROT_READ) = false := by decide
  have validProt : ¬ PROT_READ + PROT_WRITE + PROT_EXEC < uns (zw PROT_READ) := by decide
  by_cases wrap : twoPow64 ≤ uns a + pageRoundUp (uns len)
  · have aligned' : uns a % pageSize = 0 := beq_iff_eq.mp aligned
    simp only [mprotectLoaderSpec, mprotectReferenceRequest, mprotectSpec, conflict, aligned,
      nonempty, wrap, decide_true, Bool.not_true, Bool.false_or, Bool.true_or, ite_true,
      Bool.false_eq_true, ite_false, aligned'] at ok
    exact (denied (i := i) (m := m) (by decide) ok success).elim
  · simp only [mprotectLoaderSpec, mprotectReferenceRequest, conflict, aligned, nonempty,
      wrap, mode, decide_false, Bool.not_true, Bool.false_or, Bool.false_and,
      Bool.false_eq_true, ite_false, mprotectLoaderExtension, validProt] at ok
    split at ok
    · exact (denied (by decide) ok success).elim
    split at ok
    · rcases ok with failure | grant
      · exact (denied (by decide) failure success).elim
      · obtain ⟨_, _, _, _, changed, result, _⟩ := grant
        cases changed
        cases result
        rfl
    · exact (denied (by decide) ok success).elim

private theorem destroyed_refusal {i : SyscallInput} {m next : Model} {e : SyscallEffect}
    {ev : List Event} {a n : Word} {h : VmMaps}
    (ok : mmapDestroyedRefusal a n h i m (.ok e next ev))
    (success : e.ret.toInt ≥ 0) : False := by
  obtain ⟨err, _, _, _, ⟨_, member, eq⟩, rest, _⟩ := ok
  cases eq
  have eqErr : err = ENOMEM := by simpa [mmapErrnos] using member
  subst err
  obtain ⟨_, _, _, _, modified, result, _⟩ := rest
  cases modified
  cases result
  exact (not_le_of_gt (show (errnoRet ENOMEM).toInt < 0 by decide)) success

theorem reservation {i : SyscallInput} {m next : Model} {e : SyscallEffect} {ev : List Event}
    {len : Word} (ok : mmapLoaderSpec 0 len 0 34 mmapFdNone 0 i m (.ok e next ev))
    (success : e.ret.toInt ≥ 0) :
    e = { ret := e.ret, writes := [], zeros := [], unmaps := [(e.ret, zw (pageRoundUp (uns len)))] } ∧
      next.fds = m.fds := by
  have al : mmapOffAlignedB 0 = true := by decide
  have an : mmapAnonB 34 = true := by decide
  have pl : mmapPlainAnonB 34 = true := by decide
  have rw : mmapModeledB 0 34 0 = false := by decide
  have np : mmapNoaccessB 0 34 0 = true := by decide
  have nr : mmapNoreserveB 34 = false := by decide
  have ref : mmapReferenceRequest len 0 34 0 = true := by
    unfold mmapReferenceRequest
    rw [al, an, np]
    simp
  simp only [mmapLoaderSpec, ref, ite_true] at ok
  simp only [mmapSpec, al, an, rw, np, Bool.not_true, Bool.false_eq_true, ite_false, ite_true,
    pl, withMmapBacking, nr] at ok
  split at ok
  · exact (denied (by decide) ok success).elim
  rcases ok with refusal | grant
  · exact (mmap_refused refusal success).elim
  rw [bind_getModel_iff] at grant
  obtain ⟨_, _, _, _, ⟨_, _, eq⟩, rest, _⟩ := grant
  cases eq
  obtain ⟨_, _, _, _, modified, result, _⟩ := rest
  cases modified
  cases result
  exact ⟨rfl, rfl⟩

theorem anonymous_rw {i : SyscallInput} {m next : Model} {e : SyscallEffect} {ev : List Event}
    {a len : Word} (ok : mmapLoaderSpec a len 3 50 mmapFdNone 0 i m (.ok e next ev))
    (success : e.ret.toInt ≥ 0) :
    e = mkEffect a [] [(a, zw (pageRoundUp (uns len)))] ∧ next.fds = m.fds := by
  have al : mmapOffAlignedB 0 = true := by decide
  have an : mmapAnonB 50 = true := by decide
  have pl : mmapPlainAnonB 50 = true := by decide
  have rw : mmapModeledB 3 50 0 = false := by decide
  have np : mmapNoaccessB 3 50 0 = false := by decide
  have fnp : mmapFixedNoaccessB 3 50 0 = false := by decide
  have frw : mmapFixedRwB 3 50 0 = true := by decide
  have nr : mmapNoreserveB 50 = false := by decide
  have ref : mmapReferenceRequest len 3 50 0 = true := by
    unfold mmapReferenceRequest
    rw [al, an, frw]
    simp
  simp only [mmapLoaderSpec, ref, ite_true] at ok
  simp only [mmapSpec, al, an, np, rw, fnp, frw, Bool.not_true, ite_true,
    Bool.false_eq_true, ite_false, pl, mmapFixedBounds, withMmapBacking, nr] at ok
  split at ok
  · exact (denied (by decide) ok success).elim
  split at ok
  · exact (denied (by decide) ok success).elim
  rw [bind_getModel_iff] at ok
  split at ok
  · cases ok
  split at ok
  · exact (denied (by decide) ok success).elim
  split at ok
  · cases ok
  split at ok
  · rcases ok with refused | grant | destroyed
    · exact (mmap_refused refused success).elim
    · obtain ⟨_, _, _, _, ⟨_, _, eq⟩, rest, _⟩ := grant
      cases eq
      obtain ⟨_, _, _, _, modified, result, _⟩ := rest
      cases modified
      cases result
      exact ⟨rfl, rfl⟩
    · exact (destroyed_refusal destroyed success).elim
  split at ok
  · rcases ok with refused | grant
    · exact (mmap_refused refused success).elim
    · obtain ⟨_, _, _, _, ⟨chosen, ⟨ha, _⟩, eq⟩, rest, _⟩ := grant
      cases eq
      subst_vars
      obtain ⟨_, _, _, _, modified, result, _⟩ := rest
      cases modified
      cases result
      exact ⟨rfl, rfl⟩
  split at ok
  · rcases ok with refused | grant | destroyed
    · exact (mmap_refused refused success).elim
    · obtain ⟨_, _, _, _, ⟨_, _, eq⟩, rest, _⟩ := grant
      cases eq
      obtain ⟨_, _, _, _, modified, result, _⟩ := rest
      cases modified
      cases result
      exact ⟨rfl, rfl⟩
    · exact (destroyed_refusal destroyed success).elim
  · cases ok

set_option linter.constructorNameAsVariable false in
theorem unmapped {i : SyscallInput} {m next : Model} {e : SyscallEffect} {ev : List Event}
    {a len : Word} (ok : munmapSpecX86 a len i m (.ok e next ev))
    (success : e.ret.toInt ≥ 0) :
    (e = mkEffect 0 [] [] ∨ e = { ret := 0, writes := [], zeros := [], unmaps := [(a, zw (pageRoundUp (uns len)))] }) ∧ next.fds = m.fds := by
  unfold munmapSpecX86 munmapSpecWith at ok
  by_cases inputOk : (decide (uns a % pageSize ≠ 0) || wIs0 len) = true
  · simp only [inputOk, ite_true] at ok
    exact (denied (by decide) ok success).elim
  simp only [inputOk] at ok
  obtain ⟨_, _, _, _, model, rest, _⟩ := ok
  cases model
  by_cases bounds : taskSizeMaxX86 < uns a + pageRoundUp (uns len)
  · simp only [bounds, ite_true] at rest
    exact (denied (by decide) rest success).elim
  simp only [bounds, ite_false] at rest
  split at rest
  · obtain ⟨_, _, _, _, modified, tail, _⟩ := rest
    cases modified
    obtain ⟨_, _, _, _, forget, result, _⟩ := tail
    cases forget
    cases result
    exact ⟨.inr rfl, rfl⟩
  split at rest
  · cases rest
    exact ⟨.inl rfl, rfl⟩
  · cases rest

private theorem sought_file {i : SyscallInput} {m next : Model} {e : SyscallEffect}
    {ev : List Event} {fd off whence pos : Word} {path : Fs.Path}
    (ok : lseekFile fd off whence m path pos .file i m (.ok e next ev))
    (success : e.ret.toInt ≥ 0) :
    e = mkEffect e.ret [] [] ∧ next = m.withFds (fdInsert m.fds fd (.file path e.ret)) := by
  unfold lseekFile at ok
  cases hf : Fs.lookup m.fs path with
  | none =>
    simp only [hf] at ok
    cases ok
  | some bs =>
    simp only [hf] at ok
    cases hb : lseekBase whence pos (lenWord bs) with
    | none =>
      simp only [hb] at ok
      cases ok
    | some base =>
      simp only [hb] at ok
      cases hr : lseekDest base off with
      | none =>
        simp only [hr] at ok
        exact (denied (i := i) (m := m) (err := EINVAL) (by decide) ok success).elim
      | some r =>
        simp only [hr] at ok
        obtain ⟨_, _, _, _, modified, result, _⟩ := ok
        cases modified
        cases result
        exact ⟨rfl, rfl⟩

theorem sought {i : SyscallInput} {m next : Model} {e : SyscallEffect} {ev : List Event}
    {fd : Word} {path : Fs.Path} {pos : Word}
    (desc : fdLookup m.fds fd = some (.file path pos))
    (ok : lseekSpec fd 0 (zw SEEK_END) i m (.ok e next ev)) (success : e.ret.toInt ≥ 0) :
    e = mkEffect e.ret [] [] ∧ next = m.withFds (fdInsert m.fds fd (.file path e.ret)) := by
  have whence : ¬ SEEK_MAX < uns (zw SEEK_END) := by decide
  simp only [lseekSpec, bind_getModel_iff, desc, whence, ite_false] at ok
  exact sought_file ok success

theorem stated {i : SyscallInput} {m next : Model} {e : SyscallEffect} {ev : List Event}
    {fd buf : Word} {path : Fs.Path} {pos : Word} {data : List Byte}
    (desc : fdLookup m.fds fd = some (.file path pos)) (file : Fs.lookup m.fs path = some data)
    (ok : fstatSpecX86 fd buf i m (.ok e next ev)) (success : e.ret.toInt ≥ 0) :
    ∃ bs : List Byte, bs.length = STAT_SIZE_X86.toNat ∧ buf.toNat + bs.length ≤ 2 ^ 64 ∧
      e = mkEffect 0 [(buf, bs)] [] ∧ next.fds = m.fds := by
  simp only [fstatSpecX86, fstatSpecAt, bind_getModel_iff, desc, fstatFileSpecAt, bind_input_iff,
    file] at ok
  split at ok
  · exact (denied (by decide) ok success).elim
  rename_i access
  have access' : accessOkbX86 buf STAT_SIZE_X86 = true := by
    change ¬ (!accessOkbX86 buf STAT_SIZE_X86) = true at access
    simpa using access
  have bound : buf.toNat + STAT_SIZE_X86.toNat ≤ 2 ^ 64 := by
    have hsize : STAT_SIZE_X86 = 144 := rfl
    rw [hsize] at access' ⊢
    change decide (((144 : Int) + (buf.toNat : Int)) % 18446744073709551616 ≤ 140737488351232) &&
      decide ((buf.toNat : Int) ≤ (144 + (buf.toNat : Int)) % 18446744073709551616) = true at access'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at access'
    change buf.toNat + 144 ≤ 18446744073709551616
    have ha : buf.toNat < 18446744073709551616 := buf.isLt
    omega
  have length (bs : List Byte) (wf : statAbiX86.bufWf bs = true) :
      bs.length = STAT_SIZE_X86.toNat := by
    change statBufWfX86 bs = true at wf
    simp only [statBufWfX86, StatLayout.bufWf, Bool.and_eq_true, beq_iff_eq] at wf
    exact wf.1.1
  cases backed : readBytesMap i.wmem buf (zw statAbiX86.size) with
  | none => simp only [backed] at ok; cases ok
  | some old =>
    simp only [backed] at ok
    cases pin : statpinLookup m.statpins path with
    | none =>
      simp only [pin] at ok
      obtain ⟨_, _, _, _, ⟨bs, ⟨wf, _⟩, eq⟩, rest, _⟩ := ok
      cases eq
      obtain ⟨_, _, _, _, modified, result, _⟩ := rest
      cases modified
      cases result
      exact ⟨_, length _ wf, by rwa [length _ wf], rfl, rfl⟩
    | some old =>
      simp only [pin] at ok
      split at ok
      · cases ok
      obtain ⟨_, _, _, _, ⟨bs, ⟨wf, _⟩, eq⟩, result, _⟩ := ok
      cases eq
      cases result
      exact ⟨_, length _ wf, by rwa [length _ wf], rfl, rfl⟩

theorem closed {i : SyscallInput} {m next : Model} {e : SyscallEffect} {ev : List Event}
    {fd : Word} (ok : closeSpec fd i m (.ok e next ev)) (success : e.ret.toInt ≥ 0) :
    e = mkEffect 0 [] [] := by
  rw [closeSpec, bind_getModel_iff] at ok
  cases h : fdLookup m.fds fd with
  | none => rw [h] at ok; exact (denied (by decide) ok success).elim
  | some entry =>
    rw [h] at ok
    obtain ⟨_, _, _, _, modified, result, _⟩ := ok
    cases modified
    cases result
    rfl

end Silmaril.Proofs.Elf.Link.Storeld.SysLoader
