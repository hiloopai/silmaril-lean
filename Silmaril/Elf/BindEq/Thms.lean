module

public import Silmaril.Proofs.Elf.BindEq.Code

/-! # The ELF API against `ElfBind`: contents and placement

PROVED (standard axioms; proofs in `Silmaril.Proofs.Elf.BindEq`):

* `phdrs_rd`: on a file that parses to `A` (x86-64, `e_phentsize = 56`),
  the loader's reader `DynElf.Elf.phdrs` returns `A.phdrs`; `etype_rd`: `e_type`;
* `codeAt_iff : Bridge.Task.codeAt_iff` and `placement_iff : Bridge.Task.placement_iff`:
  the API's `CodeAt` and `Placement` agree with `ElfBind.CodeAt` and `ElfBind.Placement`;
* `directCall_of_roLoaded'`, `directCall_of_binds`: the code a `CodeAt` (or `Binds`) row
  names is fetchable at `base + v` in memory where `ElfBind.RoLoaded F base` holds
  (discharging both `Task.codeAt_iff` and `Task.placement_iff`, with no open goals).

`Silmaril.Proofs.Elf.BindEq.Code` remains publicly imported for existing callers referencing
`Silmaril.Proofs.Elf.BindEq.*`; new callers should prefer the public `Silmaril.Elf.BindEq.*`
declarations below.
-/

@[expose] public section

namespace Silmaril.Elf.BindEq

open Silmaril.Elf
open Silmaril.X86 (Word Byte)
open Silmaril.X86.Link (Blob)
open Silmaril.Process (Memory)

theorem phdrs_rd {r : Check.Src} {A : File} (hA : Silmaril.Elf.read.run r = some A)
    (hm : A.header.machine = 62) (he : A.header.programEntrySize = 56) :
    Silmaril.Elf.Link.DynElf.Elf.phdrs.run r = some (A.phdrs.map Bridge.phdrToDyn) :=
  Silmaril.Proofs.Elf.BindEq.phdrs_rd hA hm he

theorem etype_rd {r : Check.Src} {A : File} (hA : Silmaril.Elf.read.run r = some A) :
    Silmaril.Elf.Link.ElfBind.Elf.etype.run r = some A.header.fileType :=
  Silmaril.Proofs.Elf.BindEq.etype_rd hA

/-- Discharges `Silmaril.Elf.Bridge.Task.codeAt_iff` outright (standard axioms only). -/
theorem codeAt_iff : Bridge.Task.codeAt_iff :=
  Silmaril.Proofs.Elf.BindEq.codeAt_iff

/-- Discharges `Silmaril.Elf.Bridge.Task.placement_iff` outright (standard axioms only). -/
theorem placement_iff : Bridge.Task.placement_iff :=
  Silmaril.Proofs.Elf.BindEq.placement_iff

/-- Direct call ⊑ `RoLoaded`, outright (discharging `Task.codeAt_iff` and `Task.placement_iff`). -/
theorem directCall_of_roLoaded' {F : Blob} {A : File} (hA : Parses F A) (hx : A.header.machine = 62)
    (he : A.header.programEntrySize = 56) {base : Word} {mem : Memory} {v : Nat}
    {code : List Byte} (hcode : CodeAt F v code) (hplace : Placement F base.toNat)
    (hl : Silmaril.Elf.Link.ElfBind.RoLoaded F base mem) :
    mem.fetchBytes (base + BitVec.ofNat 64 v).toNat code.length = some code ∧
      (base + BitVec.ofNat 64 v).toNat = base.toNat + v :=
  Silmaril.Proofs.Elf.BindEq.directCall_of_roLoaded' hA hx he hcode hplace hl

/-- A `Binds` row and a placement give the code at `base + v` under `RoLoaded`. -/
theorem directCall_of_binds {F : Blob} {A : File} (hA : Parses F A) (hx : A.header.machine = 62)
    (he : A.header.programEntrySize = 56) {sel : Sel} {base : Word} {mem : Memory} {v : Nat}
    {code : List Byte} (hb : Binds F sel v code) (hplace : Placement F base.toNat)
    (hl : Silmaril.Elf.Link.ElfBind.RoLoaded F base mem) :
    mem.fetchBytes (base + BitVec.ofNat 64 v).toNat code.length = some code ∧
      (base + BitVec.ofNat 64 v).toNat = base.toNat + v :=
  Silmaril.Proofs.Elf.BindEq.directCall_of_binds hA hx he hb hplace hl

end Silmaril.Elf.BindEq
