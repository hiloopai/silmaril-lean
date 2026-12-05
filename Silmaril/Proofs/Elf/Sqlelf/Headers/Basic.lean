module

public import Silmaril.Elf.Sqlelf.Headers.Defs
public import Silmaril.Elf.Parse.Thms
public import Silmaril.Elf.CAbi.Adapters.Header.Thms

public section

namespace Silmaril.Proofs.Elf.Sqlelf.Headers

open Silmaril.Elf (Parses File parse)
open Silmaril.Elf.Sqlelf (HeaderRow HeadersTable)
open Silmaril.Elf.Sqlelf.Headers
open Silmaril.Elf.CAbi.Header
open Silmaril.Elf.CAbi.Adapters
open Silmaril.Formats.ELF (Header readHeader)
open Silmaril.X86.Link (Blob)

theorem toByteArray_size (bytes : Silmaril.Formats.ELF.Bytes) :
    (toByteArray bytes).size = bytes.size := by
  simp [toByteArray, ByteArray.size]

theorem byteAt_toByteArray (bytes : Silmaril.Formats.ELF.Bytes) (offset : Nat) :
    byteAt (toByteArray bytes) offset = bytes.toList[offset]? := by
  unfold byteAt toByteArray
  by_cases h : offset < bytes.size
  · have h' : offset < (ByteArray.mk (bytes.map fun b => b.toNat.toUInt8)).size := by
      simpa [ByteArray.size] using h
    rw [getElem?_pos _ offset h']
    have hlist : bytes.toList[offset]? = some (bytes[offset]'h) := by simp [h]
    rw [hlist]
    simp only [Option.map_some, Option.some.injEq]
    change ((bytes.map fun (b : BitVec 8) => b.toNat.toUInt8)[offset]'(by simpa using h)).toBitVec =
      bytes[offset]'h
    simp only [Array.getElem_map]
    exact BitVec.eq_of_toNat_eq (by simp)
  · have h' : ¬ offset < (ByteArray.mk (bytes.map fun b => b.toNat.toUInt8)).size := by
      simpa [ByteArray.size] using h
    rw [getElem?_neg _ offset h']
    have hlist : bytes.toList[offset]? = none := by simp [Nat.not_lt.mp h]
    rw [hlist]
    rfl

theorem readLE_toByteArray (bytes : Silmaril.Formats.ELF.Bytes) (offset width : Nat) :
    Silmaril.Elf.CAbi.Header.readLE (toByteArray bytes) offset width =
      Silmaril.Formats.ELF.readLE bytes offset width := by
  induction width generalizing offset with
  | zero => rfl
  | succ w ih =>
    simp only [Silmaril.Elf.CAbi.Header.readLE, Silmaril.Formats.ELF.HeaderSlice.readLE,
      Silmaril.Formats.ELF.readLE, byteAt_toByteArray]
    cases bytes.toList[offset]? with
    | none => rfl
    | some b =>
      change (Silmaril.Formats.ELF.HeaderSlice.readLE (byteAt (toByteArray bytes)) (offset + 1) w).bind
          (fun rest => some (b.toNat + 256 * rest)) =
        (Silmaril.Formats.ELF.readLE bytes (offset + 1) w).bind
          (fun rest => some (b.toNat + 256 * rest))
      rw [← Silmaril.Elf.CAbi.Header.readLE, ih]

theorem readLE_lt {bytes : Silmaril.Formats.ELF.Bytes} {offset width v : Nat}
    (h : Silmaril.Formats.ELF.readLE bytes offset width = some v) : v < 2 ^ (8 * width) := by
  induction width generalizing offset v with
  | zero =>
    simp [Silmaril.Formats.ELF.readLE] at h
    subst h
    decide
  | succ w ih =>
    simp only [Silmaril.Formats.ELF.readLE] at h
    obtain ⟨b, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rest, hrest, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [Option.pure_def, Option.some.injEq] at h
    subst h
    have hb : b.toNat < 256 := b.isLt
    have hr := ih hrest
    have hpow : 2 ^ (8 * (w + 1)) = 256 * 2 ^ (8 * w) := by
      rw [Nat.mul_add, Nat.pow_add, Nat.mul_comm]
    omega

theorem byteAt_eq_of_readLE1 {bytes : Silmaril.Formats.ELF.Bytes} {offset v : Nat}
    (h : Silmaril.Formats.ELF.readLE bytes offset 1 = some v) :
    ∃ b, byteAt (toByteArray bytes) offset = some b ∧ b.toNat = v := by
  unfold Silmaril.Formats.ELF.readLE at h
  obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
  unfold Silmaril.Formats.ELF.readLE at h
  change some (b.toNat + 256 * 0) = some v at h
  simp only [Nat.mul_zero, Nat.add_zero, Option.some.injEq] at h
  exact ⟨b, by rw [byteAt_toByteArray, hb], h⟩

theorem magic_of_readLE4 {bytes : Silmaril.Formats.ELF.Bytes}
    (h : Silmaril.Formats.ELF.readLE bytes 0 4 = some 0x464c457f) :
    byteAt (toByteArray bytes) 0 = some ELFMAG0 ∧
    byteAt (toByteArray bytes) 1 = some ELFMAG1 ∧
    byteAt (toByteArray bytes) 2 = some ELFMAG2 ∧
    byteAt (toByteArray bytes) 3 = some ELFMAG3 := by
  unfold Silmaril.Formats.ELF.readLE at h
  obtain ⟨b0, hb0, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r1, hr1, h⟩ := Option.bind_eq_some_iff.mp h
  simp only [Option.pure_def, Option.some.injEq] at h
  unfold Silmaril.Formats.ELF.readLE at hr1
  obtain ⟨b1, hb1, hr1⟩ := Option.bind_eq_some_iff.mp hr1
  obtain ⟨r2, hr2, hr1⟩ := Option.bind_eq_some_iff.mp hr1
  simp only [Option.pure_def, Option.some.injEq] at hr1
  unfold Silmaril.Formats.ELF.readLE at hr2
  obtain ⟨b2, hb2, hr2⟩ := Option.bind_eq_some_iff.mp hr2
  obtain ⟨r3, hr3, hr2⟩ := Option.bind_eq_some_iff.mp hr2
  simp only [Option.pure_def, Option.some.injEq] at hr2
  unfold Silmaril.Formats.ELF.readLE at hr3
  obtain ⟨b3, hb3, hr3⟩ := Option.bind_eq_some_iff.mp hr3
  unfold Silmaril.Formats.ELF.readLE at hr3
  change some (b3.toNat + 256 * 0) = some r3 at hr3
  simp only [Nat.mul_zero, Nat.add_zero, Option.some.injEq] at hr3
  have h0 : b0.toNat < 256 := b0.isLt
  have h1 : b1.toNat < 256 := b1.isLt
  have h2 : b2.toNat < 256 := b2.isLt
  have h3 : b3.toNat < 256 := b3.isLt
  have hb0_eq : b0 = ELFMAG0 := by apply BitVec.eq_of_toNat_eq; change b0.toNat = 0x7f; omega
  have hb1_eq : b1 = ELFMAG1 := by apply BitVec.eq_of_toNat_eq; change b1.toNat = 0x45; omega
  have hb2_eq : b2 = ELFMAG2 := by apply BitVec.eq_of_toNat_eq; change b2.toNat = 0x4c; omega
  have hb3_eq : b3 = ELFMAG3 := by apply BitVec.eq_of_toNat_eq; change b3.toNat = 0x46; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [byteAt_toByteArray, hb0, hb0_eq]
  · rw [byteAt_toByteArray, hb1, hb1_eq]
  · rw [byteAt_toByteArray, hb2, hb2_eq]
  · rw [byteAt_toByteArray, hb3, hb3_eq]

theorem guard_bind_some {α : Type} {p : Prop} [Decidable p] {f : Unit → Option α} {a : α}
    (h : (guard p >>= f) = some a) : p ∧ f () = some a := by
  by_cases hp : p
  · simp [guard, hp] at h; exact ⟨hp, h⟩
  · simp [guard, hp] at h

theorem guard_read_bind_some {α β : Type} {x : Option α} {c : α} [DecidableEq α]
    {f : Unit → Option β} {b : β}
    (h : (x >>= fun v => guard (v = c) >>= f) = some b) :
    x = some c ∧ f () = some b := by
  obtain ⟨v, hv, hg⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hvc, hf⟩ := guard_bind_some hg
  subst hvc
  exact ⟨hv, hf⟩

theorem readHeader_cabi {bytes : Silmaril.Formats.ELF.Bytes} {hd : Header}
    (h : readHeader bytes = some hd) :
    ∃ raw : RawEhdr,
      parseLE (toByteArray bytes) = some raw ∧
      elf64Ehdr.decodePrefixByteArray (toByteArray bytes) =
        .ok (raw, (toByteArray bytes).extract 64 (toByteArray bytes).size) ∧
      HasMagic raw ∧
      raw.e_ident.ei_class = ELFCLASS64 ∧
      raw.e_ident.ei_data = ELFDATA2LSB ∧
      raw.e_ident.ei_version = EV_CURRENT ∧
      raw.e_ident.ei_osabi.toNat = hd.osABI ∧
      raw.e_ident.ei_abiversion.toNat = hd.abiVersion ∧
      raw.e_type.toNat = hd.fileType ∧
      raw.e_machine.toNat = hd.machine ∧
      raw.e_version.toNat = hd.version ∧
      raw.e_entry.toNat = hd.entry := by
  unfold readHeader at h
  obtain ⟨hsize, h⟩ := guard_bind_some h
  obtain ⟨hmag_rd, h⟩ := guard_read_bind_some h
  obtain ⟨hcls_rd, h⟩ := guard_read_bind_some h
  obtain ⟨hdat_rd, h⟩ := guard_read_bind_some h
  obtain ⟨hver_rd, h⟩ := guard_read_bind_some h
  obtain ⟨osABI, hosABI, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨abiVersion, habiVersion, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨fileType, hfileType, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨machine, hmachine, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨version, hversion, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨entry, hentry, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
  simp only [Option.pure_def, Option.some.injEq] at h
  subst h
  have hsize_ba : Silmaril.Elf.CAbi.Header.headerSize ≤ (toByteArray bytes).size := by
    rw [toByteArray_size]; exact hsize
  obtain ⟨raw, hpref, hparse⟩ := elf64Ehdr_decodePrefixByteArray_of_ge (toByteArray bytes) hsize_ba
  refine ⟨raw, hparse, hpref, ?_⟩
  have hparse' := hparse
  unfold parseLE at hparse'
  obtain ⟨_, hparse'⟩ := guard_bind_some hparse'
  obtain ⟨ident, hident, hparse'⟩ := Option.bind_eq_some_iff.mp hparse'
  obtain ⟨etype, hetype, hparse'⟩ := Option.bind_eq_some_iff.mp hparse'
  obtain ⟨emach, hemach, hparse'⟩ := Option.bind_eq_some_iff.mp hparse'
  obtain ⟨ever, hever, hparse'⟩ := Option.bind_eq_some_iff.mp hparse'
  obtain ⟨eentry, heentry, hparse'⟩ := Option.bind_eq_some_iff.mp hparse'
  obtain ⟨_, -, hparse'⟩ := Option.bind_eq_some_iff.mp hparse'
  obtain ⟨_, -, hparse'⟩ := Option.bind_eq_some_iff.mp hparse'
  obtain ⟨_, -, hparse'⟩ := Option.bind_eq_some_iff.mp hparse'
  obtain ⟨_, -, hparse'⟩ := Option.bind_eq_some_iff.mp hparse'
  obtain ⟨_, -, hparse'⟩ := Option.bind_eq_some_iff.mp hparse'
  obtain ⟨_, -, hparse'⟩ := Option.bind_eq_some_iff.mp hparse'
  obtain ⟨_, -, hparse'⟩ := Option.bind_eq_some_iff.mp hparse'
  obtain ⟨_, -, hparse'⟩ := Option.bind_eq_some_iff.mp hparse'
  obtain ⟨_, -, hparse'⟩ := Option.bind_eq_some_iff.mp hparse'
  simp only [Option.pure_def, Option.some.injEq] at hparse'
  subst hparse'
  obtain ⟨hm0, hm1, hm2, hm3⟩ := magic_of_readLE4 hmag_rd
  obtain ⟨bcls, hbcls, hbcls_n⟩ := byteAt_eq_of_readLE1 hcls_rd
  obtain ⟨bdat, hbdat, hbdat_n⟩ := byteAt_eq_of_readLE1 hdat_rd
  obtain ⟨bver, hbver, hbver_n⟩ := byteAt_eq_of_readLE1 hver_rd
  obtain ⟨bos, hbos, hbos_n⟩ := byteAt_eq_of_readLE1 hosABI
  obtain ⟨babi, hbabi, hbabi_n⟩ := byteAt_eq_of_readLE1 habiVersion
  unfold readIdent at hident
  dsimp only at hident
  rw [hm0, hm1, hm2, hm3, hbcls, hbdat, hbver, hbos, hbabi] at hident
  change (do
    let p0 ← byteAt (toByteArray bytes) 9
    let p1 ← byteAt (toByteArray bytes) 10
    let p2 ← byteAt (toByteArray bytes) 11
    let p3 ← byteAt (toByteArray bytes) 12
    let p4 ← byteAt (toByteArray bytes) 13
    let p5 ← byteAt (toByteArray bytes) 14
    let p6 ← byteAt (toByteArray bytes) 15
    pure ⟨ELFMAG0, ELFMAG1, ELFMAG2, ELFMAG3, bcls, bdat, bver, bos, babi,
      p0, p1, p2, p3, p4, p5, p6⟩) = some ident at hident
  obtain ⟨_, -, hident⟩ := Option.bind_eq_some_iff.mp hident
  obtain ⟨_, -, hident⟩ := Option.bind_eq_some_iff.mp hident
  obtain ⟨_, -, hident⟩ := Option.bind_eq_some_iff.mp hident
  obtain ⟨_, -, hident⟩ := Option.bind_eq_some_iff.mp hident
  obtain ⟨_, -, hident⟩ := Option.bind_eq_some_iff.mp hident
  obtain ⟨_, -, hident⟩ := Option.bind_eq_some_iff.mp hident
  obtain ⟨_, -, hident⟩ := Option.bind_eq_some_iff.mp hident
  simp only [Option.pure_def, Option.some.injEq] at hident
  subst hident
  have hcls_eq' : bcls = ELFCLASS64 := BitVec.eq_of_toNat_eq hbcls_n
  have hdat_eq' : bdat = ELFDATA2LSB := BitVec.eq_of_toNat_eq hbdat_n
  have hver_eq' : bver = EV_CURRENT := BitVec.eq_of_toNat_eq hbver_n
  have hetype_eq : etype.toNat = fileType := by
    unfold readHalf at hetype
    rw [readLE_toByteArray, hfileType] at hetype
    simp only [Option.map_some, Option.some.injEq] at hetype
    subst hetype
    exact Nat.mod_eq_of_lt (readLE_lt hfileType)
  have hemach_eq : emach.toNat = machine := by
    unfold readHalf at hemach
    rw [readLE_toByteArray, hmachine] at hemach
    simp only [Option.map_some, Option.some.injEq] at hemach
    subst hemach
    exact Nat.mod_eq_of_lt (readLE_lt hmachine)
  have hever_eq : ever.toNat = version := by
    unfold readWord at hever
    rw [readLE_toByteArray, hversion] at hever
    simp only [Option.map_some, Option.some.injEq] at hever
    subst hever
    exact Nat.mod_eq_of_lt (readLE_lt hversion)
  have heentry_eq : eentry.toNat = entry := by
    unfold readWide at heentry
    rw [readLE_toByteArray, hentry] at heentry
    simp only [Option.map_some, Option.some.injEq] at heentry
    subst heentry
    exact Nat.mod_eq_of_lt (readLE_lt hentry)
  exact ⟨⟨rfl, rfl, rfl, rfl⟩, hcls_eq', hdat_eq', hver_eq', hbos_n, hbabi_n,
    hetype_eq, hemach_eq, hever_eq, heentry_eq⟩

theorem ofBlob_invalid_iff (path : String) (F : Blob) :
    ofBlob path F = .invalid ↔ parse F = none := by
  unfold ofBlob ofFile
  cases parse F with
  | none => simp
  | some A =>
    simp only [reduceCtorEq, iff_false]
    cases row? path F.bytes A <;> simp

theorem row?_eq_some {path : String} {bytes : Silmaril.Formats.ELF.Bytes} {A : File}
    {r : HeaderRow} (h : row? path bytes A = some r) :
    r.path = path ∧
    fileTypeName? A.header.fileType = some r.type ∧
    machineName? A.header.machine = some r.machine ∧
    r.version = "CURRENT" ∧
    r.entry = A.header.entry ∧
    isPie? bytes A = some r.isPie := by
  unfold row? at h
  obtain ⟨ty, hty, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ma, hma, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ver, hver, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨pie, hpie, h⟩ := Option.bind_eq_some_iff.mp h
  simp only [Option.pure_def, Option.some.injEq] at h
  subst h
  have hver' : ver = "CURRENT" := by
    simp [versionName?, EV_NONE, EV_CURRENT] at hver
    exact hver.symm
  exact ⟨rfl, hty, hma, hver', rfl, hpie⟩

theorem ofFile_rows {path : String} {bytes : Silmaril.Formats.ELF.Bytes} {A : File}
    {t : HeadersTable String} (h : ofFile path bytes A = .rows t) :
    ∃ r, t.rows = [r] ∧ row? path bytes A = some r := by
  unfold ofFile at h
  cases hr : row? path bytes A with
  | none => rw [hr] at h; cases h
  | some r =>
    rw [hr] at h
    cases h
    exact ⟨r, rfl, rfl⟩

theorem ofBlob_rows {path : String} {F : Blob} {t : HeadersTable String}
    (h : ofBlob path F = .rows t) :
    ∃ A, Parses F A ∧ ofFile path F.bytes A = .rows t := by
  unfold ofBlob at h
  cases hA : parse F with
  | none => rw [hA] at h; cases h
  | some A => rw [hA] at h; exact ⟨A, hA, h⟩

theorem ofBlob_rows_cabi {path : String} {F : Blob} {t : HeadersTable String}
    (h : ofBlob path F = .rows t) :
    ∃ A raw r, Parses F A ∧ readHeader F.bytes = some A.header ∧
      parseLE (toByteArray F.bytes) = some raw ∧
      elf64Ehdr.decodePrefixByteArray (toByteArray F.bytes) =
        .ok (raw, (toByteArray F.bytes).extract 64 (toByteArray F.bytes).size) ∧
      t.rows = [r] ∧
      r.path = path ∧
      fileTypeName? raw.e_type.toNat = some r.type ∧
      machineName? raw.e_machine.toNat = some r.machine ∧
      versionName? raw.e_ident.ei_version.toNat = some r.version ∧
      r.entry = raw.e_entry.toNat ∧
      isPie? F.bytes A = some r.isPie := by
  obtain ⟨A, hA, hf⟩ := ofBlob_rows h
  obtain ⟨r, ht, hr⟩ := ofFile_rows hf
  obtain ⟨hpath, hty, hma, hver, hentry, hpie⟩ := row?_eq_some hr
  have hhd := hA.readHeader
  obtain ⟨raw, hparse, hpref, -, -, -, heiv, -, -, hetype, hemach, -, heentry⟩ :=
    readHeader_cabi hhd
  refine ⟨A, raw, r, hA, hhd, hparse, hpref, ht, hpath, ?_, ?_, ?_, ?_, hpie⟩
  · rw [hetype]; exact hty
  · rw [hemach]; exact hma
  · rw [heiv, hver]; rfl
  · rw [heentry]; exact hentry

theorem ofBlob_rows_strict_x86_64 {path : String} {F : Blob} {t : HeadersTable String}
    (h : ofBlob path F = .rows t)
    (hLinux : ∀ A, Parses F A →
      A.header.version = 1 ∧ A.header.osABI = ELFOSABI_LINUX.toNat ∧
      A.header.abiVersion = 0 ∧ A.header.machine = EM_X86_64.toNat) :
    ∃ A v r, Parses F A ∧
      parseStrict (toByteArray F.bytes) = some v ∧
      elf64EhdrX86_64.decodePrefixByteArray (toByteArray F.bytes) =
        .ok (v, (toByteArray F.bytes).extract 64 (toByteArray F.bytes).size) ∧
      t.rows = [r] ∧
      r.machine = "X86_64" ∧
      r.entry = v.1.1.1.1.e_entry.toNat := by
  obtain ⟨A, hA, hf⟩ := ofBlob_rows h
  obtain ⟨r, ht, hr⟩ := ofFile_rows hf
  obtain ⟨-, -, hma, -, hentry, -⟩ := row?_eq_some hr
  obtain ⟨hver1, hos3, habi0, hmach62⟩ := hLinux A hA
  have hhd := hA.readHeader
  obtain ⟨raw, hparse, hpref, hmag, hcls, hdat, heiv, hos, habi, -, hemach, hever, heentry⟩ :=
    readHeader_cabi hhd
  have hprof : StrictX86_64Profile raw := by
    refine ⟨hmag, ⟨hcls, hdat, heiv, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · apply BitVec.eq_of_toNat_eq; rw [hever, hver1]; rfl
    · apply BitVec.eq_of_toNat_eq; rw [hos, hos3]
    · apply BitVec.eq_of_toNat_eq; rw [habi, habi0]; rfl
    · apply BitVec.eq_of_toNat_eq; rw [hemach, hmach62]
  have hisX : IsX86_64 raw := hprof.2.2.2
  have hstrict : parseStrict (toByteArray F.bytes) =
      some ⟨⟨⟨⟨raw, hprof.1⟩, hprof.2.1⟩, hprof.2.2.1⟩, hisX⟩ := by
    rw [parseStrict_eq_bind_validateX86_64, hparse]
    simp [validateX86_64, hprof.1, hprof.2.1, hprof.2.2.1, hisX]
  have hsize_ba : Silmaril.Elf.CAbi.Header.headerSize ≤ (toByteArray F.bytes).size := by
    have hge : 64 ≤ F.bytes.size := by
      unfold readHeader at hhd
      obtain ⟨_, hsz, -⟩ := Option.bind_eq_some_iff.mp hhd
      simp [guard] at hsz; exact hsz
    rw [toByteArray_size]; exact hge
  have hprefX : elf64EhdrX86_64.decodePrefixByteArray (toByteArray F.bytes) =
      .ok (⟨⟨⟨⟨raw, hprof.1⟩, hprof.2.1⟩, hprof.2.2.1⟩, hisX⟩,
        (toByteArray F.bytes).extract 64 (toByteArray F.bytes).size) :=
    (elf64EhdrX86_64_decodePrefixByteArray_eq_ok_iff (toByteArray F.bytes) hsize_ba _ _).mpr
      ⟨hstrict, rfl⟩
  have hmach_str : r.machine = "X86_64" := by
    rw [hmach62] at hma
    simp [machineName?, EM_NONE, EM_386, EM_ARM, EM_X86_64] at hma
    exact hma.symm
  exact ⟨A, _, r, hA, hstrict, hprefX, ht, hmach_str, by rw [hentry, heentry]⟩

end Silmaril.Proofs.Elf.Sqlelf.Headers
