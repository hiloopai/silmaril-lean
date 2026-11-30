module

public import Silmaril.Formats.ELF.Object
public import Silmaril.Formats.Sqlite.DateTime.Defs
public import Silmaril.X86.PureLeaf.Contract.Defs

/-! SQLite 3.54.1's retained `validJulianDay` in a dedicated ET_REL text section. -/

@[expose] public section

namespace Silmaril.Elf.Corpus.SqliteJulianDay

open Silmaril.Formats Silmaril.Formats.Sqlite
open Silmaril.X86 (Word)
open Silmaril.X86.PureLeaf

/-- The section base is supplied at placement time. Require a unique local
function that fills the section and reject every relocation targeting that
section. Relocations in other sections can refer to the function. -/
def extract (file : ELF.ObjectFile) : Option FunctionObject := do
  let elfName (s : String) : ELF.NameBytes := s.toUTF8.data.toList.map (BitVec.ofNat 8 ∘ UInt8.toNat)
  guard (file.header.fileType = 1 ∧ file.header.machine = 62)
  let [symbol] := file.symbols.filter (·.name == elfName "validJulianDay") | none
  guard (symbol.kind = 2 ∧ symbol.binding = 0 ∧ symbol.raw.value = 0)
  let index := symbol.raw.sectionIndex
  let text ← file.sections[index]?
  guard (text.name = elfName ".text.validJulianDay" ∧ text.header.kind = 1 ∧
    text.header.flags % 8 = 6 ∧ 0 < symbol.raw.size ∧
    symbol.raw.size = text.header.size ∧ symbol.raw.size = text.data.size)
  guard (!file.relocations.any (·.targetSection == index))
  return ⟨⟨0, text.data.toList⟩, 0, .sysv64, []⟩

/-- The raw object and its selected section, before executable placement. -/
def Bound (raw : ELF.Bytes) (f : FunctionObject) : Prop :=
  (ELF.readObject raw >>= extract) = some f

/-- Exact body emitted by the pinned retention build. -/
def object : FunctionObject :=
  ⟨⟨0, [0x48, 0xb8, 0xff, 0xfd, 0x72, 0x10, 0x40, 0xa6, 0x01, 0x00,
        0x48, 0x39, 0xf8, 0x0f, 0x93, 0xc0, 0x0f, 0xb6, 0xc0, 0xc3]⟩, 0, .sysv64, []⟩

/-- Candidate emitted by sqlite-pure-propose for the body above. -/
def candidate : List RegisterOp :=
  [.moveRax64 0x1a6401072fdff, .cmpReg64 .rax .rdi, .setAeAl, .zeroExtendAl]

def result (arg : Word) : Word :=
  if DateTime.validIJD arg.toInt then 1 else 0

end Silmaril.Elf.Corpus.SqliteJulianDay
