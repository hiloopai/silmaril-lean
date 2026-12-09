module

public import Silmaril.Elf.Facts.Defs
public import Silmaril.Elf.SymbolCode.Window.Defs

/-! # Declared code extents of ELF symbols (`Silmaril.Elf.SymbolCode`)

A **key** is `(table section index, entry index)` in one file; a symbol's name is data (names are
not unique, and `.symtab` may spell versions into names). `SymCode F p t i name off code` says:
under profile `p`, entry `i` of the symbol table in section `t` of `F` is named `name`, passes
the **pinned checks** below, its declared extent starts at file offset `off`, and the file holds
exactly `code` there.

**Pinned checks** (`codeOffset`), each failing with its own `Reject`:
1. the profile is a linked image (`ET_EXEC`/`ET_DYN`; `ET_REL` values are section-relative and
   its bytes carry unapplied relocations);
2. the symbol is `STT_FUNC` (data, `STT_GNU_IFUNC`, `STT_FILE`, … are rejected);
3. it is defined in an ordinary section (`st_shndx` neither `SHN_UNDEF` nor `≥ SHN_LORESERVE`);
4. that section is file-backed `SHT_PROGBITS` with `SHF_ALLOC` and `SHF_EXECINSTR`;
5. `st_size > 0`, and `[st_value, st_value + st_size) ⊆ [sh_addr, sh_addr + sh_size)`;
6. the file offset is `sh_offset + (st_value - sh_addr)` (explicit VA → offset translation).

**Not claimed**: that the bytes are instructions, that the extent is a whole function (or the
only one), any ABI property. The input is never executed.
-/

@[expose] public section

namespace Silmaril.Elf.SymbolCode

open Silmaril.Formats.ELF (NameBytes ObjectSymbol)
open Silmaril.Elf.Link.DynElf (blobRead)
open Silmaril.X86.Link (Blob)

/-- **An explicit profile**: `e_machine`, `e_type` and the object kind (ELF64/LSB/current
are enforced by the reader). -/
structure Profile where
  machine : Nat
  fileType : Nat
  kind : Kind
  deriving DecidableEq, Repr

def Profile.Matches (p : Profile) (A : File) : Prop :=
  A.header.machine = p.machine ∧ A.header.fileType = p.fileType ∧ A.kind = p.kind

instance (p : Profile) (A : File) : Decidable (p.Matches A) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- x86-64 position-independent executable. -/
def x86_64Pie : Profile := ⟨62, ET_DYN, .pie⟩

/-- Why an entry has no checked code extent. -/
inductive Reject where
  | notSymbolTable | noEntry | relocatable | notFunction | undefined | special (index : Nat)
  | noSection | notProgbits | notAllocExec | zeroSize | outOfSection
  deriving DecidableEq, Repr

/-- Entry `i` of the symbol table in section `t` (by section index, not by table kind). -/
def entryAt (A : File) (t i : Nat) : Except Reject ObjectSymbol :=
  match A.sections[t]? with
  | some ⟨_, _, .symbols _ es⟩ => match es[i]? with
    | some s => .ok s
    | none => .error .noEntry
  | _ => .error .notSymbolTable

/-- All entry indices of the table in section `t` named exactly `n`. -/
def namedIn (A : File) (t : Nat) (n : NameBytes) : List Nat :=
  match A.sections[t]? with
  | some ⟨_, _, .symbols _ es⟩ => (es.zipIdx.filter (·.1.name == n)).map (·.2)
  | _ => []

/-- **The pinned checks**, and the file offset of the declared extent. -/
def codeOffset (A : File) (s : ObjectSymbol) : Except Reject Nat :=
  if A.header.fileType = ET_REL then .error .relocatable
  else if s.raw.kind ≠ 2 then .error .notFunction
  else if s.raw.sectionIndex = 0 then .error .undefined
  else if 0xff00 ≤ s.raw.sectionIndex then .error (.special s.raw.sectionIndex)
  else match A.sections[s.raw.sectionIndex]? with
    | none => .error .noSection
    | some sec =>
      if sec.header.kind ≠ SHT_PROGBITS then .error .notProgbits
      else if sec.header.flags / SHF_ALLOC % 2 ≠ 1 ∨ sec.header.flags / SHF_EXECINSTR % 2 ≠ 1 then
        .error .notAllocExec
      else if s.raw.size = 0 then .error .zeroSize
      else if sec.header.address ≤ s.raw.value ∧
          s.raw.value + s.raw.size ≤ sec.header.address + sec.header.size then
        .ok (sec.header.offset + (s.raw.value - sec.header.address))
      else .error .outOfSection

/-- **Entry `i` of table section `t` of `F`, under profile `p`, is the function `name` whose
declared extent at file offset `off` holds exactly `code`.** -/
def SymCode (F : Blob) (p : Profile) (t i : Nat) (name : NameBytes) (off : Nat)
    (code : List (BitVec 8)) : Prop :=
  ∃ A, Parses F A ∧ p.Matches A ∧ ∃ s, entryAt A t i = .ok s ∧ s.name = name ∧
    codeOffset A s = .ok off ∧ code.length = s.raw.size ∧
    blobRead F off code.length = some (Blob.valueLE code)

end Silmaril.Elf.SymbolCode
