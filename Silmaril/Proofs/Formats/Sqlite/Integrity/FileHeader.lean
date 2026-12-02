module

public import Silmaril.Formats.Sqlite.Integrity.FileHeader.Defs
public import Silmaril.Formats.Sqlite.Integrity.Layout.Defs
public import Silmaril.Formats.Sqlite.File.Verdict.Defs
import Silmaril.Formats.Sqlite.File.Verdict.Thms
import Silmaril.Formats.Sqlite.Integrity.Layout.Thms
import Silmaril.Formats.Sqlite.Integrity.Check.Thms
import Silmaril.Formats.Sqlite.Integrity.Physical.Thms

public section

namespace Silmaril.Proofs.Formats.Sqlite.Integrity.FileHeader

open Silmaril.Formats Silmaril.Formats.Sqlite Silmaril.Formats.Sqlite.Integrity

theorem fieldD_of_be? {s : Bytes} {o w v : Nat} (h : (File.View.ofBytes s).be? o w = some v) :
    File.fieldD s o w = v := by
  simp [File.fieldD, h]

/-- The three fraction bytes, read together or one by one. -/
theorem fractions_iff (v : File.View) :
    v.be? 21 3 = some (64 * 65536 + 32 * 256 + 32) ↔
      v.be? 21 1 = some 64 ∧ v.be? 22 1 = some 32 ∧ v.be? 23 1 = some 32 := by
  unfold File.View.be?
  rw [show List.range 3 = [0, 1, 2] by decide, show List.range 1 = [0] by decide]
  cases ha : v.get? 21 <;> cases hb : v.get? 22 <;> cases hc : v.get? 23 <;>
    simp_all [List.foldlM_cons]
  rename_i a b c
  have := a.toNat_lt
  have := b.toNat_lt
  have := c.toNat_lt
  omega

theorem magicOk_iff (s : Bytes) :
    File.magicOk s = true ↔ ∀ i < 16, (File.View.ofBytes s).get? i = File.headerMagic[i]? := by
  simp [File.magicOk, List.all_eq_true]

/-- The raw header of a file, read field by field. -/
def rawOf (s : Bytes) : Header where
  pageSizeField := File.fieldD s 16 2
  writeVersion := File.fieldD s 18 1
  readVersion := File.fieldD s 19 1
  reserved := File.fieldD s 20 1
  changeCounter := File.fieldD s 24 4
  pageCount := File.fieldD s 28 4
  freelistTrunk := File.fieldD s 32 4
  freelistCount := File.fieldD s 36 4
  schemaFormat := File.fieldD s 44 4
  largestRoot := File.fieldD s 52 4
  encoding := File.fieldD s 56 4
  incrementalVacuum := File.fieldD s 64 4
  versionValidFor := File.fieldD s 92 4

/-- What `parseHeader?` checks and reads, as `fieldD` values. -/
theorem parseHeader?_fields {s : Bytes} {h : File.Header} (hp : File.parseHeader? s = some h) :
    100 ≤ s.length ∧ File.magicOk s = true ∧
    File.fieldD s 21 1 = 64 ∧ File.fieldD s 22 1 = 32 ∧ File.fieldD s 23 1 = 32 ∧
    h.pageSize = File.rawPageSize s ∧ h.writeVersion = File.fieldD s 18 1 ∧
    h.readVersion = File.fieldD s 19 1 ∧ h.reserved = File.fieldD s 20 1 ∧
    h.changeCounter = File.fieldD s 24 4 ∧ h.rawPageCount = File.fieldD s 28 4 ∧
    h.freelistTrunk = File.fieldD s 32 4 ∧ h.freelistCount = File.fieldD s 36 4 ∧
    h.schemaFormat = File.fieldD s 44 4 ∧ h.largestRoot = File.fieldD s 52 4 ∧
    File.TextEncoding.ofNat? (File.fieldD s 56 4) = some h.encoding ∧
    h.incrementalVacuum = (File.fieldD s 64 4 != 0) ∧ h.versionValidFor = File.fieldD s 92 4 := by
  have h100 : 100 ≤ s.length := by
    by_contra hlt
    simp [File.parseHeader?, show s.length < 100 by omega] at hp
  simp (disch := omega) only [File.parseHeader?, File.be?_eq_fieldD, Option.bind_eq_bind,
    Option.bind_some, show ¬ s.length < 100 from by omega, ↓reduceIte,
    Option.ite_none_left_eq_some, Option.bind_eq_some_iff, Bool.not_eq_true, Bool.or_eq_false_iff,
    Bool.and_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq, decide_eq_false_iff_not,
    Option.pure_def, Option.some.injEq] at hp
  obtain ⟨hmagic, -, ⟨⟨hf1, hf2⟩, hf3⟩, -, enc, henc, -, hdeq⟩ := hp
  subst hdeq
  exact ⟨h100, by simpa [File.magicOk] using hmagic, hf1, hf2, hf3, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, henc, rfl, rfl⟩

/-- A header `parseHeader?` accepts is Integrity's header of the file. -/
theorem parseHeader?_headerAt {s : Bytes} {h : File.Header} (hp : File.parseHeader? s = some h) :
    HeaderAt s (rawOf s) := by
  obtain ⟨h100, hmagic, hf1, hf2, hf3, -⟩ := parseHeader?_fields hp
  exact {
    magic := (magicOk_iff s).mp hmagic
    fractions := (fractions_iff _).mpr ⟨by rw [File.be?_eq_fieldD (by omega), hf1],
      by rw [File.be?_eq_fieldD (by omega), hf2], by rw [File.be?_eq_fieldD (by omega), hf3]⟩
    pageSizeField := File.be?_eq_fieldD (by omega)
    writeVersion := File.be?_eq_fieldD (by omega)
    readVersion := File.be?_eq_fieldD (by omega)
    reserved := File.be?_eq_fieldD (by omega)
    changeCounter := File.be?_eq_fieldD (by omega)
    pageCount := File.be?_eq_fieldD (by omega)
    freelistTrunk := File.be?_eq_fieldD (by omega)
    freelistCount := File.be?_eq_fieldD (by omega)
    schemaFormat := File.be?_eq_fieldD (by omega)
    largestRoot := File.be?_eq_fieldD (by omega)
    encoding := File.be?_eq_fieldD (by omega)
    incrementalVacuum := File.be?_eq_fieldD (by omega)
    versionValidFor := File.be?_eq_fieldD (by omega) }

/-- On a file both read, the two header readers agree. -/
theorem parseHeader?_agrees {s : Bytes} {h : File.Header} {raw : Header}
    (hp : File.parseHeader? s = some h) (hr : HeaderAt s raw) : raw.Agrees h := by
  obtain ⟨-, -, -, -, -, hps, hw, hrv, hres, hcc, hpc, htr, hfc, hsf, hlr, henc, hiv, hvv⟩ :=
    parseHeader?_fields hp
  exact {
    pageSize := by
      simp [Header.pageSize, pageSizeOfField, hps, File.rawPageSize,
        ← fieldD_of_be? hr.pageSizeField]
    writeVersion := by rw [hw, fieldD_of_be? hr.writeVersion]
    readVersion := by rw [hrv, fieldD_of_be? hr.readVersion]
    reserved := by rw [hres, fieldD_of_be? hr.reserved]
    changeCounter := by rw [hcc, fieldD_of_be? hr.changeCounter]
    pageCount := by rw [hpc, fieldD_of_be? hr.pageCount]
    freelistTrunk := by rw [htr, fieldD_of_be? hr.freelistTrunk]
    freelistCount := by rw [hfc, fieldD_of_be? hr.freelistCount]
    schemaFormat := by rw [hsf, fieldD_of_be? hr.schemaFormat]
    largestRoot := by rw [hlr, fieldD_of_be? hr.largestRoot]
    encoding := by rw [← fieldD_of_be? hr.encoding]; exact henc
    incrementalVacuum := by rw [hiv, fieldD_of_be? hr.incrementalVacuum]
    versionValidFor := by rw [hvv, fieldD_of_be? hr.versionValidFor] }

/-- An admitted image's header is `parseHeader?`'s, and its page count is the
authoritative header count or else the number of whole pages. -/
theorem parse?_some {s : Bytes} {image : File.Image} (hp : File.parse? s = some image) :
    File.parseHeader? s = some image.header ∧
      image.pageCount = if image.header.pageCountValid then image.header.rawPageCount
        else s.length / image.header.pageSize := by
  simp only [File.parse?, Option.bind_eq_bind, Option.bind_eq_some_iff] at hp
  obtain ⟨hd, hh, hrest⟩ := hp
  simp only [Option.ite_none_left_eq_some, Option.some.injEq] at hrest
  obtain ⟨-, -, rfl⟩ := hrest
  exact ⟨hh, rfl⟩

theorem realizes_agrees {s : Bytes} {db : Database} {image : File.Image} (hr : Realizes s db)
    (hp : File.parse? s = some image) : db.header.Agrees image.header :=
  parseHeader?_agrees (parse?_some hp).1 hr.header

theorem pageCount_eq {s : Bytes} {db : Database} {image : File.Image} (hr : Realizes s db)
    (hs : PhysicalSupported db) (hp : File.parse? s = some image) :
    image.pageCount = db.pages.length := by
  have ha := realizes_agrees hr hp
  obtain ⟨-, hpc⟩ := parse?_some hp
  have hv : image.header.pageCountValid = true := by
    simp [File.Header.pageCountValid, ← ha.pageCount, ← ha.changeCounter, ← ha.versionValidFor,
      hs.pageCount.1, hs.pageCount.2]
  simp only [hpc, hv, ↓reduceIte]
  rw [← ha.pageCount, hr.pageCount]

theorem rawPageSize_eq {s : Bytes} {raw : Header} (hr : HeaderAt s raw) :
    File.rawPageSize s = raw.pageSize := by
  simp [File.rawPageSize, Header.pageSize, pageSizeOfField, fieldD_of_be? hr.pageSizeField]

theorem validPageSize_of_geometry {raw : Header} {n : Nat} (hg : raw.GeometryValid n) :
    File.validPageSize raw.pageSize = true := by
  have hl := (legalPageSizeField_iff raw.pageSizeField).mpr ⟨hg.field, hg.pageSize⟩
  simp [legalPageSizeField] at hl
  rcases hl with h | h | h | h | h | h | h | h <;>
    simp [File.validPageSize, Header.pageSize, pageSizeOfField, h]

theorem pageSize_ge {raw : Header} {n : Nat} (hg : raw.GeometryValid n) : 512 ≤ raw.pageSize := by
  have h := validPageSize_of_geometry hg
  simp [File.validPageSize] at h
  omega

/-- The header fields of a physically supported, geometry-valid database, as
`fieldD` values. -/
theorem supported_fields {s : Bytes} {db : Database} (hr : HeaderAt s db.header)
    (hs : PhysicalSupported db) (hg : db.header.GeometryValid s.length) :
    File.magicOk s = true ∧ File.validPageSize (File.rawPageSize s) = true ∧
    512 ≤ File.rawPageSize s ∧ 512 ≤ s.length ∧
    File.fieldD s 18 1 = 1 ∧ File.fieldD s 19 1 = 1 ∧
    480 ≤ File.rawPageSize s - File.fieldD s 20 1 ∧
    File.fieldD s 21 1 = 64 ∧ File.fieldD s 22 1 = 32 ∧ File.fieldD s 23 1 = 32 ∧
    File.fieldD s 28 4 * File.rawPageSize s ≤ s.length ∧ File.fieldD s 28 4 ≤ 4294967294 ∧
    File.fieldD s 28 4 ≤ File.fileCount s ∧
    File.fieldD s 32 4 = 0 ∧ File.fieldD s 36 4 = 0 ∧
    1 ≤ File.fieldD s 44 4 ∧ File.fieldD s 44 4 ≤ 4 ∧ File.fieldD s 52 4 = 0 ∧
    File.fieldD s 56 4 = 1 ∧ File.fieldD s 64 4 = 0 := by
  have hps := rawPageSize_eq hr
  have hpos := pageSize_ge hg
  obtain ⟨f21, f22, f23⟩ := (fractions_iff _).mp hr.fractions
  have hin : db.header.pageCount * db.header.pageSize ≤ s.length := hg.inFile
  have hus : 480 ≤ db.header.pageSize - db.header.reserved := hg.usable
  have hlen : 512 ≤ s.length :=
    Nat.le_trans hpos (Nat.le_trans (Nat.le_mul_of_pos_left _ hg.nonempty) hin)
  have hdiv : db.header.pageCount ≤ s.length / db.header.pageSize :=
    (Nat.le_div_iff_mul_le (by omega)).mpr hin
  have hfile : s.length / db.header.pageSize ≤ File.fileCount s := by
    unfold File.fileCount
    rw [hps]
    exact Nat.div_le_div_right (by omega)
  rw [fieldD_of_be? hr.writeVersion, fieldD_of_be? hr.readVersion, fieldD_of_be? hr.reserved,
    fieldD_of_be? f21, fieldD_of_be? f22, fieldD_of_be? f23, fieldD_of_be? hr.pageCount,
    fieldD_of_be? hr.freelistTrunk, fieldD_of_be? hr.freelistCount,
    fieldD_of_be? hr.schemaFormat, fieldD_of_be? hr.largestRoot, fieldD_of_be? hr.encoding,
    fieldD_of_be? hr.incrementalVacuum, hps]
  exact ⟨(magicOk_iff s).mpr hr.magic, validPageSize_of_geometry hg, hpos, hlen,
    hs.journal.2, hs.journal.1, hus, rfl, rfl, rfl, hin, hg.limit, Nat.le_trans hdiv hfile,
    hs.freelist.1, hs.freelist.2, hs.schemaFormat.1, hs.schemaFormat.2, hs.autoVacuum.1,
    hs.encoding, hs.autoVacuum.2⟩

theorem invalid_false {s : Bytes} {db : Database} (hr : HeaderAt s db.header)
    (hs : PhysicalSupported db) (hg : db.header.GeometryValid s.length) (r : File.Invalid) :
    File.Invalid.check s r = false := by
  obtain ⟨hm, hv, -, -, -, h19, h20, h21, h22, h23, -, -, h28, h32, h36, h44, h44', h52, -, h64⟩ :=
    supported_fields hr hs hg
  cases r <;> simp only [File.Invalid.check]
  · simp [hm]
  · simp [hv]
  · simp [h19]
  · simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
    exact .inr (by omega)
  · simp [h21, h22, h23]
  · simp only [decide_eq_false_iff_not]
    omega
  · simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
    exact .inr (by omega)
  · simp [h32]
  · simp [h36]
  · simp [h52]
  · simp [h64]

theorem unsupported_cases {s : Bytes} {db : Database} (hr : HeaderAt s db.header)
    (hs : PhysicalSupported db) (hg : db.header.GeometryValid s.length) {r : File.Unsupported}
    (hu : File.Unsupported.check s r = true) :
    r = .reservedZone ∨ r = .partialPage ∨ r = .pageLimit := by
  obtain ⟨-, -, -, hlen, h18, h19, -, -, -, -, -, -, -, -, -, -, h44, -, h56, -⟩ :=
    supported_fields hr hs hg
  cases r <;> simp only [File.Unsupported.check] at hu <;> simp_all <;> omega

theorem supported_of_pass {profile : Profile} {policy : Policy} {interp : Interpretation}
    {db : Database} (h : check profile policy interp db = .pass) :
    PhysicalSupported db ∧ PhysicalSpec policy db := by
  have hspec := (check_pass_iff profile policy interp db).mp h
  cases profile with
  | quick =>
    have hq : QuickSpec policy interp db := hspec
    exact ⟨hq.physicalSupported, hq.physical⟩
  | full =>
    have hf : FullSpec policy interp db := hspec
    exact ⟨hf.quick.physicalSupported, hf.quick.physical⟩

theorem geometry_of_pass {s : Bytes} {db : Database} {profile : Profile} {policy : Policy}
    {interp : Interpretation} (hr : Realizes s db) (h : check profile policy interp db = .pass) :
    db.header.GeometryValid s.length := by
  have hg := (supported_of_pass h).2.geometry
  rwa [hr.fileLength] at hg

theorem verdict_ne_invalid_of_pass {s : Bytes} {db : Database} {profile : Profile}
    {policy : Policy} {interp : Interpretation} (hr : Realizes s db)
    (h : check profile policy interp db = .pass) (r : File.Invalid) :
    File.verdict s ≠ .invalid r := by
  intro hv
  have hcheck := (File.verdict_invalid hv).2.2
  rw [invalid_false hr.header (supported_of_pass h).1 (geometry_of_pass hr h) r] at hcheck
  cases hcheck

theorem verdict_unsupported_of_pass {s : Bytes} {db : Database} {profile : Profile}
    {policy : Policy} {interp : Interpretation} (hr : Realizes s db)
    (h : check profile policy interp db = .pass) {r : File.Unsupported}
    (hv : File.verdict s = .unsupported r) :
    r = .reservedZone ∨ r = .partialPage ∨ r = .pageLimit :=
  unsupported_cases hr.header (supported_of_pass h).1 (geometry_of_pass hr h)
    (File.verdict_unsupported hv).2.1

theorem parse?_of_pass_exact {s : Bytes} {db : Database} {profile : Profile} {policy : Policy}
    {interp : Interpretation} (hr : Realizes s db) (h : check profile policy interp db = .pass)
    (ht : policy.trailing = .exact) (hz : File.reservedZoneZero s = true) :
    ∃ image, File.parse? s = some image ∧ image.pageCount = db.pages.length := by
  obtain ⟨hs, hspec⟩ := supported_of_pass h
  have hg := geometry_of_pass hr h
  have hexact : s.length = db.header.pageCount * db.header.pageSize := by
    have htr := hspec.trailing
    rw [ht] at htr
    simpa [Trailing.Allows, hr.fileLength, Header.logicalLength] using htr
  have hps := rawPageSize_eq hr.header
  have hpos := pageSize_ge hg
  have hlen : 100 ≤ s.length := by
    have := (supported_fields hr.header hs hg).2.2.2.1
    omega
  have hsome : (File.parse? s).isSome = true := by
    refine File.parse?_isSome_iff.mpr ⟨hlen, invalid_false hr.header hs hg, fun r => ?_⟩
    cases hu : File.Unsupported.check s r
    · rfl
    · exfalso
      rcases unsupported_cases hr.header hs hg hu with rfl | rfl | rfl <;>
        simp only [File.Unsupported.check] at hu
      · simp [hz] at hu
      · simp [hps, hexact] at hu
      · simp only [hps, hexact, Nat.mul_div_cancel _ (show 0 < db.header.pageSize by omega),
          decide_eq_true_eq] at hu
        exact absurd hg.limit (by omega)
  obtain ⟨image, hi⟩ := Option.isSome_iff_exists.mp hsome
  exact ⟨image, hi, pageCount_eq hr hs hi⟩

end Silmaril.Proofs.Formats.Sqlite.Integrity.FileHeader
