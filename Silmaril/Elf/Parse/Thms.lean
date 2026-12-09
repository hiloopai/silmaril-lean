module

public import Silmaril.Elf.Parse.Defs
public import Silmaril.Formats.ELF.HeaderSlice.Defs
import Silmaril.Proofs.Elf.Parse.Readers

/-! # The parse problem: uniqueness and the certified record readers

PROVED (standard axioms):

* `parses_unique`: a file has at most one parse;
* **the header is exactly the certified header.** `Parse.header_run`: on every byte oracle,
  `Parse.header` is `HeaderSlice.decodeFields` (identification checks, no profile);
  `Parse.header_run_blobRead`: on a file it is `Silmaril.Formats.ELF.readHeader` of its bytes
  (both need the 64 header bytes; neither checks `e_machine`, `e_version` or `e_ehsize`);
  `Parse.decode_eq`: `HeaderSlice.decode` is that header filtered by `HeaderSlice.Valid`;
* **the tables differ only by a header profile.** `Parse.readProgramHeaders_eq`,
  `Parse.readSectionHeaders_eq`: the certified table readers are `Parse.phdrs` and
  `Parse.shdrs` under `Parse.PhdrsProfile` and `Parse.ShdrsProfile`, which those do not check
  (no `PN_XNUM`/`SHN_LORESERVE` escapes, tables after the ELF header, a zero `e_shoff` when
  `e_shnum = 0`, `e_shstrndx` in range). The parse accepts more headers; when it and a
  certified reader both succeed they agree. Under the profile there is no extra failure mode:
  entry sizes and the table fitting in the file are checked by both;
* `Parses.readHeader`, `Parses.readProgramHeaders`, `Parses.readSectionHeaders`: a parse's
  header and (under the profiles) its program and section headers are what the certified
  readers return. The section bodies, names and loader view have no certified counterpart here.
-/

public section

namespace Silmaril.Elf

open Silmaril.Formats.ELF (Header readHeader readProgramHeaders readSectionHeaders)
open Silmaril.Formats.ELF.HeaderSlice (decode decodeFields Valid)
open Silmaril.Elf.Link.DynElf (Rd blobRead)
open Silmaril.X86.Link (Blob)

/-- A file has at most one parse. -/
theorem parses_unique {F : Blob} {A B : File} (hA : Parses F A) (hB : Parses F B) : A = B :=
  Option.some.inj (hA.symm.trans hB)

namespace Parse

/-- `header` is the fixed-field decoder of `HeaderSlice`, on every byte oracle. -/
theorem header_run (r : Nat → Nat → Option Nat) : header.run r = decodeFields r :=
  Proofs.Elf.Parse.header_run r

/-- On a file, `header` is the certified `readHeader` of its bytes. -/
theorem header_run_blobRead (F : Blob) : header.run (blobRead F) = readHeader F.bytes :=
  Proofs.Elf.Parse.header_run_blobRead F

/-- The profiled header decoder is `header` filtered by `HeaderSlice.Valid`. -/
theorem decode_eq (r : Nat → Nat → Option Nat) (fileSize : Nat) :
    decode r fileSize = (header.run r).filter fun h => decide (Valid fileSize h) := by
  rw [header_run]; rfl

/-- The certified program-header reader is `phdrs` under `PhdrsProfile`. -/
theorem readProgramHeaders_eq (F : Blob) (h : Header) :
    readProgramHeaders F.bytes h = if PhdrsProfile h then (phdrs h).run (blobRead F) else none :=
  Proofs.Elf.Parse.readProgramHeaders_eq F h

/-- The certified section-header reader is `shdrs` under `ShdrsProfile`. -/
theorem readSectionHeaders_eq (F : Blob) (h : Header) :
    readSectionHeaders F.bytes h = if ShdrsProfile h then (shdrs h).run (blobRead F) else none :=
  Proofs.Elf.Parse.readSectionHeaders_eq F h

/-- `sections` keeps the section headers, in order. -/
theorem sections_headers {r : Nat → Nat → Option Nat} {h : Header}
    {shs : List Silmaril.Formats.ELF.SectionHeader} {secs : List Section}
    (hs : (sections h shs).run r = some secs) : secs.map (·.header) = shs :=
  Proofs.Elf.Parse.sections_headers hs

end Parse

/-- The header of a parse is the certified header of the file. -/
theorem Parses.readHeader {F : Blob} {A : File} (hA : Parses F A) :
    readHeader F.bytes = some A.header := by
  obtain ⟨_, hh, -⟩ := Proofs.Elf.Parse.parses_inv hA
  rw [← Parse.header_run_blobRead, hh]

/-- Under `PhdrsProfile`, the program headers of a parse are the certified ones. -/
theorem Parses.readProgramHeaders {F : Blob} {A : File} (hA : Parses F A)
    (hp : Parse.PhdrsProfile A.header) : readProgramHeaders F.bytes A.header = some A.phdrs := by
  obtain ⟨_, -, hph, -⟩ := Proofs.Elf.Parse.parses_inv hA
  simp [Parse.readProgramHeaders_eq, hp, hph]

/-- Under `ShdrsProfile`, the section headers of a parse are the certified ones. -/
theorem Parses.readSectionHeaders {F : Blob} {A : File} (hA : Parses F A)
    (hp : Parse.ShdrsProfile A.header) :
    readSectionHeaders F.bytes A.header = some (A.sections.map (·.header)) := by
  obtain ⟨_, -, -, hsh, hsec⟩ := Proofs.Elf.Parse.parses_inv hA
  simp [Parse.readSectionHeaders_eq, hp, hsh, Parse.sections_headers hsec]

end Silmaril.Elf
