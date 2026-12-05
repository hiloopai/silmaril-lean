module

public import Silmaril.Elf.Parse.Defs
public import Silmaril.Formats.ELF.HeaderSlice.Defs
import Silmaril.Elf.Link.Dyn.Elf.Thms
import Silmaril.X86.Link.Blob.Thms

/-! # The parse's header and table readers against the certified record readers

* `header_run`: `Parse.header` is `HeaderSlice.decodeFields`, on every byte oracle;
* `header_run_blobRead`: on a file it is `Silmaril.Formats.ELF.readHeader` of its bytes;
* `readProgramHeaders_eq`, `readSectionHeaders_eq`: the certified table readers are `phdrs` and
  `shdrs` restricted to `PhdrsProfile` and `ShdrsProfile`;
* `parses_inv`: the header, program headers and section headers of a parse.
-/

public section

namespace Silmaril.Proofs.Elf.Parse

open Silmaril.Elf Silmaril.Elf.Parse
open Silmaril.Elf.Link.DynElf (Rd blobRead)
open Silmaril.X86.Link (Blob)
open Silmaril.X86.Link.Blob (readLEN readHeaderN readProgramHeaderN readSectionHeaderN
  readProgramHeadersN readSectionHeadersN readTableN)
open Silmaril.Formats.ELF.HeaderSlice (decodeFields SliceReader Field)
open Silmaril.Formats.ELF (Header ProgramHeader SectionHeader readHeader readProgramHeaders
  readSectionHeaders)

/-! ## Equations of `Rd.run` -/

theorem run_bind' {α β : Type} (r : Nat → Nat → Option Nat) (p : Rd α) (f : α → Rd β) :
    (p >>= f).run r = (p.run r).bind fun a => (f a).run r :=
  Rd.run_bind r p f

theorem run_le (r : Nat → Nat → Option Nat) (o w : Nat) : (Rd.le o w).run r = r o w := by
  simp only [Rd.le, Rd.run]
  cases r o w <;> rfl

theorem run_guard (r : Nat → Nat → Option Nat) (c : Prop) [Decidable c] :
    (Rd.guard c).run r = if c then some () else none := by
  unfold Rd.guard
  split <;> rfl

theorem run_pure' {α : Type} (r : Nat → Nat → Option Nat) (a : α) :
    (pure a : Rd α).run r = some a := rfl

theorem bind_inv {α β : Type} {r : Nat → Nat → Option Nat} {p : Rd α} {f : α → Rd β} {b : β}
    (h : (p >>= f).run r = some b) : ∃ a, p.run r = some a ∧ (f a).run r = some b := by
  rw [run_bind'] at h
  exact Option.bind_eq_some_iff.mp h

theorem run_mapM_loop {α β : Type} (r : Nat → Nat → Option Nat) (f : α → Rd β) :
    ∀ (l : List α) (acc : List β),
      (List.mapM.loop f l acc).run r = List.mapM.loop (fun a => (f a).run r) l acc
  | [], _ => rfl
  | a :: l, acc => by
    show (f a >>= fun x => List.mapM.loop f l (x :: acc)).run r =
      ((f a).run r >>= fun x => List.mapM.loop (fun a => (f a).run r) l (x :: acc))
    rw [run_bind']
    simp only [run_mapM_loop r f l]
    rfl

/-- `Rd.run` commutes with `List.mapM`. -/
theorem run_mapM {α β : Type} (r : Nat → Nat → Option Nat) (f : α → Rd β) (l : List α) :
    (l.mapM f).run r = l.mapM fun a => (f a).run r :=
  run_mapM_loop r f l []

/-! ## The header -/

theorem run_le_bind {β : Type} (r : Nat → Nat → Option Nat) (o w : Nat) (f : Nat → Rd β) :
    (Rd.le o w >>= f).run r = r o w >>= fun a => (f a).run r := by
  show (Rd.read o w fun v => (Rd.pure v).bind f).run r = _
  simp only [Rd.run]
  cases r o w <;> rfl

theorem run_guard_bind {β : Type} (r : Nat → Nat → Option Nat) (c : Prop) [Decidable c]
    (f : Unit → Rd β) : (Rd.guard c >>= f).run r = guard c >>= fun a => (f a).run r := by
  unfold Rd.guard
  split <;> simp_all [guard] <;> rfl

theorem header_run (r : Nat → Nat → Option Nat) :
    Parse.header.run r = decodeFields r := by
  simp only [Parse.header, Silmaril.Elf.Link.DynElf.Elf.u8, Silmaril.Elf.Link.DynElf.Elf.u16,
    Silmaril.Elf.Link.DynElf.Elf.u32, Silmaril.Elf.Link.DynElf.Elf.u64, run_le_bind,
    run_guard_bind]
  rfl

theorem decodeFields_none {r : SliceReader} (h : r 62 2 = none) :
    decodeFields r = none := by
  simp only [decodeFields, Field.read, Field.slice, h, bind, Option.bind_none,
    Option.bind_fun_none]

/-- `readHeaderN` needs no separate size guard: its last field ends at byte 64. -/
theorem readHeaderN_eq (n len : Nat) :
    readHeaderN n len = decodeFields (readLEN n len) := by
  show (guard (64 ≤ len) >>= fun _ => decodeFields (readLEN n len)) = _
  by_cases h : 64 ≤ len
  · simp [h]
  · have last : readLEN n len 62 2 = none := by simp [readLEN]; omega
    simp [h, decodeFields_none last]

theorem header_run_blobRead (F : Blob) : Parse.header.run (blobRead F) = readHeader F.bytes := by
  rw [Blob.bytes, Silmaril.X86.Link.Blob.readHeader_bytesOf, readHeaderN_eq, header_run]
  rfl

/-! ## The tables -/

theorem phdr_run (F : Blob) (o : Nat) :
    (Parse.phdr o).run (blobRead F) = readProgramHeaderN F.n F.len o := by
  simp only [Parse.phdr, readProgramHeaderN, Silmaril.Elf.Link.DynElf.Elf.u32,
    Silmaril.Elf.Link.DynElf.Elf.u64, run_le_bind]
  rfl

theorem shdr_run (F : Blob) (o : Nat) :
    (Parse.shdr o).run (blobRead F) = readSectionHeaderN F.n F.len o := by
  simp only [Parse.shdr, readSectionHeaderN, Silmaril.Elf.Link.DynElf.Elf.u32,
    Silmaril.Elf.Link.DynElf.Elf.u64, run_le_bind]
  rfl

theorem readProgramHeaderN_fits {n len o : Nat} {ph : ProgramHeader}
    (h : readProgramHeaderN n len o = some ph) : o + 56 ≤ len := by
  by_contra hc
  have : readLEN n len (o + 48) 8 = none := by simp [readLEN]; omega
  simp [readProgramHeaderN, this] at h

theorem readSectionHeaderN_fits {n len o : Nat} {sh : SectionHeader}
    (h : readSectionHeaderN n len o = some sh) : o + 64 ≤ len := by
  by_contra hc
  have : readLEN n len (o + 56) 8 = none := by simp [readLEN]; omega
  simp [readSectionHeaderN, this] at h

theorem mapM_some_mem {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {out : List β}, l.mapM f = some out → ∀ a ∈ l, (f a).isSome
  | [], _, _, a, ha => by cases ha
  | x :: l, out, h, a, ha => by
    rw [List.mapM_cons] at h
    obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨bs, hbs, -⟩ := Option.bind_eq_some_iff.mp h
    rcases List.mem_cons.mp ha with rfl | ha
    · simp [hb]
    · exact mapM_some_mem hbs a ha

/-- A table of `k` records of `w` bytes read without a span guard succeeds only if it fits. -/
theorem table_fits {R : Type} {reader : Nat → Option R} {o w k len : Nat} {out : List R}
    (fits : ∀ p r, reader p = some r → p + w ≤ len) (hk : k ≠ 0)
    (h : (List.range k).mapM (fun i => reader (o + w * i)) = some out) : o + w * k ≤ len := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  have hs := mapM_some_mem h k (List.mem_range.mpr (Nat.lt_succ_self k))
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hs
  have := fits _ _ hr
  rw [Nat.mul_succ]
  omega

/-- An unguarded table read is the guarded one: it fails exactly when the table does not fit. -/
theorem mapM_table_eq {R : Type} {reader : Nat → Option R} {o w k len : Nat}
    (fits : ∀ p r, reader p = some r → p + w ≤ len) (hk : k ≠ 0) :
    (List.range k).mapM (fun i => reader (o + w * i)) =
      readTableN reader len o w k := by
  unfold readTableN
  by_cases hf : o + w * k ≤ len
  · simp [hf]
  · simp only [hf, guard_false]
    cases hm : (List.range k).mapM (fun i => reader (o + w * i)) with
    | none => rfl
    | some out => exact absurd (table_fits fits hk hm) hf

theorem phdrs_run (F : Blob) (h : Header) (hk : h.programCount ≠ 0) :
    (Parse.phdrs h).run (blobRead F) = if h.programEntrySize = 56 then
      readTableN (readProgramHeaderN F.n F.len) F.len h.programOffset 56 h.programCount
    else none := by
  simp only [Parse.phdrs, hk, ite_false, run_bind', run_guard]
  by_cases he : h.programEntrySize = 56
  · simp only [he, ite_true, Option.bind_some]
    rw [run_mapM]
    simp only [phdr_run]
    exact mapM_table_eq (fun _ _ => readProgramHeaderN_fits) hk
  · simp [he]

theorem shdrs_run (F : Blob) (h : Header) (hk : h.sectionCount ≠ 0) :
    (Parse.shdrs h).run (blobRead F) = if h.sectionEntrySize = 64 then
      readTableN (readSectionHeaderN F.n F.len) F.len h.sectionOffset 64 h.sectionCount
    else none := by
  simp only [Parse.shdrs, hk, ite_false, run_bind', run_guard]
  by_cases he : h.sectionEntrySize = 64
  · simp only [he, ite_true, Option.bind_some]
    rw [run_mapM]
    simp only [shdr_run]
    exact mapM_table_eq (fun _ _ => readSectionHeaderN_fits) hk
  · simp [he]

theorem readProgramHeaders_eq (F : Blob) (h : Header) :
    readProgramHeaders F.bytes h =
      if PhdrsProfile h then (Parse.phdrs h).run (blobRead F) else none := by
  rw [Blob.bytes, Silmaril.X86.Link.Blob.readProgramHeaders_bytesOf]
  by_cases hk : h.programCount = 0
  · simp [readProgramHeadersN, PhdrsProfile, Parse.phdrs, hk, run_pure']
  · rw [phdrs_run F h hk]
    by_cases hc : h.programCount < 0xffff <;> by_cases he : h.programEntrySize = 56 <;>
      by_cases ho : 64 ≤ h.programOffset <;>
      simp [readProgramHeadersN, PhdrsProfile, hk, hc, he, ho]

theorem readSectionHeaders_eq (F : Blob) (h : Header) :
    readSectionHeaders F.bytes h =
      if ShdrsProfile h then (Parse.shdrs h).run (blobRead F) else none := by
  rw [Blob.bytes, Silmaril.X86.Link.Blob.readSectionHeaders_bytesOf]
  by_cases hk : h.sectionCount = 0
  · by_cases hn : h.sectionNameIndex = 0 <;> by_cases ho : h.sectionOffset = 0 <;>
      simp [readSectionHeadersN, ShdrsProfile, Parse.shdrs, hk, hn, ho, run_pure']
  · rw [shdrs_run F h hk]
    by_cases hc : h.sectionCount < 0xff00 <;> by_cases hn : h.sectionNameIndex < 0xff00 <;>
      by_cases he : h.sectionEntrySize = 64 <;> by_cases ho : 64 ≤ h.sectionOffset <;>
      by_cases hi : h.sectionNameIndex < h.sectionCount <;>
      simp [readSectionHeadersN, ShdrsProfile, hk, hc, hn, he, ho, hi]

/-! ## A parse -/

theorem mapM_headers {α : Type} {g : α → Option Section} {key : α → SectionHeader}
    (hg : ∀ a s, g a = some s → s.header = key a) :
    ∀ {l : List α} {out : List Section}, l.mapM g = some out → out.map (·.header) = l.map key
  | [], out, h => by simp at h; simp [← h]
  | a :: l, out, h => by
    rw [List.mapM_cons] at h
    obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ss, hss, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    simp [hg a s hs, mapM_headers hg hss]

/-- `sections` keeps the section headers, in order. -/
theorem sections_headers {r : Nat → Nat → Option Nat} {h : Header} {shs : List SectionHeader}
    {secs : List Section} (hs : (Parse.sections h shs).run r = some secs) :
    secs.map (·.header) = shs := by
  unfold Parse.sections at hs
  split at hs
  · rename_i he
    cases hs
    simp [List.isEmpty_iff.mp he]
  · obtain ⟨names, -, hs⟩ := bind_inv hs
    rw [run_mapM] at hs
    have := mapM_headers (key := id) (fun sh s hgs => by
      obtain ⟨n, -, hgs⟩ := bind_inv hgs
      obtain ⟨b, -, hgs⟩ := bind_inv hgs
      cases hgs
      rfl) hs
    simpa using this

theorem parses_inv {F : Blob} {A : File} (hA : Parses F A) :
    ∃ shs, Parse.header.run (blobRead F) = some A.header ∧
      (Parse.phdrs A.header).run (blobRead F) = some A.phdrs ∧
      (Parse.shdrs A.header).run (blobRead F) = some shs ∧
      (Parse.sections A.header shs).run (blobRead F) = some A.sections := by
  unfold Parses parse Silmaril.Elf.read at hA
  obtain ⟨h, hh, hA⟩ := bind_inv hA
  obtain ⟨phs, hp, hA⟩ := bind_inv hA
  obtain ⟨shs, hs, hA⟩ := bind_inv hA
  obtain ⟨secs, hsec, hA⟩ := bind_inv hA
  obtain ⟨_, -, hA⟩ := bind_inv hA
  obtain ⟨_, -, hA⟩ := bind_inv hA
  obtain ⟨_, -, hA⟩ := bind_inv hA
  obtain ⟨_, -, hA⟩ := bind_inv hA
  obtain ⟨_, -, hA⟩ := bind_inv hA
  cases hA
  exact ⟨shs, hh, hp, hs, hsec⟩

end Silmaril.Proofs.Elf.Parse
