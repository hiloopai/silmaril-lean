module

public import Silmaril.Elf.Bridge.Defs
public import Silmaril.Elf.Link.ElfBind.Thms
public import Silmaril.Elf.Check.Thms
public import Silmaril.Elf.Staged.Split.Defs
public import Silmaril.Proofs.Elf.Bridge.Silmaril
import Silmaril.Proofs.Elf.Bridge.Projections

/-! # Bridges: consequences

PROVED, conditionally on the named bridge goals (taken as hypotheses, never assumed):

* `directCall_of_roLoaded`: **direct-call ⊑ `RoLoaded`**. In memory where the read-only segments
  of `F` are loaded at `base` (`ElfBind.RoLoaded`), the code an API fact `CodeAt` names is
  fetchable at `base + v`: the premise of a direct-call function specification. From `ElfBind.code_loaded` with `Task.codeAt_iff` and
  `Task.placement_iff` (both proved outright in `Silmaril.Elf.BindEq.Thms`, which exports the
  unconditional `Silmaril.Elf.BindEq.directCall_of_roLoaded'` and `directCall_of_binds`).
* `directCall_of_exeLoaded`: the same from the loader relation `Dyn.ExeLoaded`, with
  `Task.roLoaded_of_exeLoaded`.

PROVED outright:

* `check_sound` (`Task.check_sound`): the checker `Silmaril.Elf.Check.file`, whose
  soundness is `Check.file_sound`. `Task.check_sound` (`Nonempty Checker`) only asks for *a*
  sound checker; the content is that this one succeeds on real files within budget: parse rows
  over large files run it on pages (`Check.parses_of_pages`).
* `Check.header_silmaril` (`Task.header_silmaril`): the parse's header is silmaril's
  `readHeader` of the same bytes (`Silmaril.Proofs.Elf.Bridge.Silmaril`);
* `Check.tables_silmaril` (`Task.tables_silmaril`): whenever silmaril's program and section
  header readers succeed, they return the parse's tables.

What the conversions to the loader's records keep (PROVED outright):

* `toDynName_injective`: names convert without loss.
* `phdrToDyn_eq_iff`, `phdrToDyn_forgets`: a loader `Phdr` keeps six of the eight program header
  fields; `p_paddr` and `p_align` are dropped, so facts about them do not transfer.
* `dynInfoOf_split`: the loader's header view of a parse reads only its layout's program headers
  and its loader view's dynamic entries (`Staged.Split`), never a section.
* `vToOff_dynInfoOf`: the loader's `DynElf.Elf.vToOff` is `File.vToOff` (and
  `Staged.Layout.offsetOf`, `Staged.offsetOf_layout`).
-/

@[expose] public section

namespace Silmaril.Elf.Bridge

open Silmaril.X86.Link (Blob)
open Silmaril.X86 (Word Byte)
open Silmaril.Process (Memory)

theorem directCall_of_roLoaded (hc : Task.codeAt_iff) (hp : Task.placement_iff)
    {F : Blob} {A : File} (hA : Parses F A) (hx : A.header.machine = 62)
    (he : A.header.programEntrySize = 56)
    {base : Word} {mem : Memory} {v : Nat} {code : List Byte}
    (hcode : CodeAt F v code) (hplace : Placement F base.toNat) (hl : Silmaril.Elf.Link.ElfBind.RoLoaded F base mem) :
    mem.fetchBytes (base + BitVec.ofNat 64 v).toNat code.length = some code ∧
      (base + BitVec.ofNat 64 v).toNat = base.toNat + v :=
  let h := Silmaril.Elf.Link.ElfBind.code_loaded ((hc F A v code hA hx).2 hcode) ((hp F A base hA hx he).2 hplace) hl
  ⟨h.1, h.2.1⟩

theorem directCall_of_exeLoaded (hc : Task.codeAt_iff) (hp : Task.placement_iff)
    (hel : Task.roLoaded_of_exeLoaded)
    {F : Blob} {A : File} (hA : Parses F A) (hx : A.header.machine = 62)
    (he : A.header.programEntrySize = 56) (hdyn : A.isDynamic)
    (hcons : A.DynConsistent) (hnt : NoTextRel A)
    {fs : List Blob} {base : Word} {bs : List Word} {ifn : Word → Option Word} {lazy : Bool}
    (hgot : lazy = true → NoLazyGotRo A)
    {res : Word} {mem : Memory} {v : Nat} {code : List Byte}
    (hcode : CodeAt F v code) (hplace : Placement F base.toNat)
    (hl : Silmaril.Elf.Link.Dyn.ExeLoaded (F :: fs) (base :: bs) ifn lazy res mem) :
    mem.fetchBytes (base + BitVec.ofNat 64 v).toNat code.length = some code ∧
      (base + BitVec.ofNat 64 v).toNat = base.toNat + v :=
  directCall_of_roLoaded hc hp hA hx he hcode hplace
    (hel F A fs base bs ifn lazy res mem hA hx hdyn hcons hnt hgot ((hp F A base hA hx he).2 hplace) hl)

/-- **The parse builder's checker**: `Check.file` on the whole file (rows run it on pages
instead: `Check.parses_of_pages`). -/
def checker : Checker where
  name := "Silmaril.Elf.Check.file"
  check F A := Check.file (Silmaril.Elf.Link.DynElf.blobRead F) A
  sound _ _ h := Check.file_sound (Check.sub_blobRead _) h

theorem check_sound : Task.check_sound := ⟨checker⟩

/-! ## What the conversions keep -/

theorem toDynName_injective : Function.Injective toDynName :=
  List.map_injective_iff.2 fun _ _ h => BitVec.eq_of_toNat_eq h

/-- **A loader `Phdr` keeps six fields** of a program header (not `p_paddr`, `p_align`). -/
theorem phdrToDyn_eq_iff {p q : Silmaril.Formats.ELF.ProgramHeader} :
    phdrToDyn p = phdrToDyn q ↔ p.kind = q.kind ∧ p.flags = q.flags ∧ p.offset = q.offset ∧
      p.virtualAddress = q.virtualAddress ∧ p.fileSize = q.fileSize ∧
        p.memorySize = q.memorySize := by
  simp [phdrToDyn]

/-- `p_paddr` and `p_align` do not reach the loader's records. -/
theorem phdrToDyn_forgets (p : Silmaril.Formats.ELF.ProgramHeader) (paddr align : Nat) :
    phdrToDyn { p with physicalAddress := paddr, alignment := align } = phdrToDyn p := rfl

/-- **The loader's header view factors through the stage views**: program headers from the
layout, dynamic entries from the loader view. -/
theorem dynInfoOf_split (A : File) :
    dynInfoOf A = ⟨A.layout.phdrs.map phdrToDyn, A.loader.dynamic.map fun e => (e.tag, e.val)⟩ :=
  rfl

/-- **The loader's `vToOff` is `File.vToOff`.** -/
theorem vToOff_dynInfoOf (A : File) (v : Nat) :
    Silmaril.Elf.Link.DynElf.Elf.vToOff (dynInfoOf A).phs v = A.vToOff v :=
  Proofs.Elf.Bridge.Projections.vToOff_dynInfoOf A v

end Silmaril.Elf.Bridge
