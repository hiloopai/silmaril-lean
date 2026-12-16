module

import Silmaril.Elf.CAbi.Header.Reflect.Thms
meta import Silmaril.Elf.CAbi.Header.Reflect.Thms
import Silmaril.Formats.Sqlite.File.Header.Reflect.Thms
meta import Silmaril.Formats.Sqlite.File.Header.Reflect.Thms

import Silmaril.Elf.CAbi.EntryHeader.Reflect.Thms
meta import Silmaril.Elf.CAbi.EntryHeader.Reflect.Thms
import Silmaril.Formats.Sqlite.Wal.Header.Reflect.Thms
meta import Silmaril.Formats.Sqlite.Wal.Header.Reflect.Thms

/-! Read header bytes only. Print C11 assertions for the local <elf.h>. -/

open Silmaril Elf.CAbi.Header

private def prefixBytes (path : String) (n : Nat) : IO ByteArray := do
  let f ← IO.FS.Handle.mk path .read
  let b ← f.read n.toUSize
  unless b.size == n do throw (IO.userError s!"short header in {path}")
  return b

private def checkElf (obj lib : String) : IO Unit := do
  let b ← prefixBytes obj 52
  unless probe? b == some ⟨.elf32, .little⟩ do throw (IO.userError "expected ELF32 LE")
  let l := (Field.record UInt32).defaultLayout
  unless readHalf b (l.offset Field.e_type.position) == some ET_REL &&
      readHalf b (l.offset Field.e_ehsize.position) == some 52 do
    throw (IO.userError "expected a 52-byte relocatable header")

  let b ← prefixBytes lib 64
  unless probe? b == some ⟨.elf64, .little⟩ do throw (IO.userError "expected ELF64 LE")
  let some h := parseLE b | throw (IO.userError "cannot read ELF64 header")
  let entry : UInt64 := h.getField .e_entry
  let offset : UInt64 := h.getField .e_phoff
  let kind : UInt16 := h.getField .e_type
  let l := (Field.record UInt64).defaultLayout
  unless kind.toBitVec == ET_DYN && h.e_machine == EM_X86_64 &&
      readWide b (l.offset Field.e_entry.position) == some entry.toBitVec &&
      readWide b (l.offset Field.e_phoff.position) == some offset.toBitVec &&
      (Shaped.elf64 h).bytes == b do
    throw (IO.userError "ELF64 shared library header mismatch")

open Formats.Sqlite.File.Header in
private def checkDatabase (path : String) : IO Unit := do
  let b ← prefixBytes path 100
  let some h := (Raw.decode? b).bind Raw.validate? | throw (IO.userError "invalid SQLite header")
  let l := Raw.Field.record.defaultLayout
  for f in Raw.Field.all do
    let s := (l.row f.position).span
    let bytes : Vector UInt8 f.width := h.slot f
    unless bytes.toArray == (b.extract s.start s.stop).data do
      throw (IO.userError s!"SQLite slot mismatch at {f.label}")
  unless h.raw.value .pageSize == 1 && h.header.pageSize == 65536 &&
      h.raw.value .userVersion == 0x01020304 do
    throw (IO.userError "SQLite test database values differ")

open Elf.CAbi EntryHeader in
private def checkEntry (k : Kind) (path : String) : IO Unit := do
  let b ← prefixBytes path k.record.defaultLayout.size
  let bytes := b.data.toList.map UInt8.toBitVec
  let raw : Option k.Source := match k with
    | .program => Program.readRawList bytes 0
    | .sectionHeader => Section.readRawList bytes 0
  let some h := raw.bind (check? k) | throw (IO.userError "cannot decode ELF table entry")
  for i in List.finRange k.fields.count do
    let f := k.fields.fromFin i
    let p := (CReflect.bindingOf (Checked k)).field (0 : Fin 1) f
    let n := Word.toNat (k.wide f) (h.getField f)
    unless readLE b p.offset p.node.layout.size == some n do
      throw (IO.userError s!"ELF slot mismatch at {k.fields.name f}")

open Formats.Sqlite.Wal in
private def checkWal (path : String) : IO Unit := do
  let b ← prefixBytes path 32
  let some h := (Header.read b).check? | throw (IO.userError "WAL page size overflow")
  unless headerOk b h.raw && h.getField .pageSize == 65536 do
    throw (IO.userError "SQLite test WAL header mismatch")
  for w in Header.Word.all do
    let p := (CReflect.bindingOf Header.Checked).field (0 : Fin 1) w
    unless h.getField w == be32 b p.offset do throw (IO.userError "WAL word mismatch")

private def emit (name : String) (slots : CReflect.Slots) (l : CLayout.Layout slots.count) :
    IO Unit := do
  IO.println s!"_Static_assert(sizeof({name}) == {l.size}, \"size\");"
  IO.println s!"_Static_assert(_Alignof({name}) == {l.alignment}, \"alignment\");"
  for i in List.finRange slots.count do
    let label := slots.name (slots.fromFin i)
    let s := (l.row i).span
    IO.println s!"_Static_assert(offsetof({name}, {label}) == {s.start}, \"offset\");"
    IO.println s!"_Static_assert(sizeof((({name} *)0)->{label}) == {s.length}, \"width\");"

open Elf.CAbi.EntryHeader in
public def main (args : List String) : IO Unit := do
  let [lib, dir] := args | throw (IO.userError "expected library and fixture directory")
  checkElf (dir ++ "/rel.o") lib
  checkDatabase (dir ++ "/db")
  checkEntry .program (dir ++ "/ph")
  checkEntry .sectionHeader (dir ++ "/sh")
  checkWal (dir ++ "/wal")
  IO.println "#include <stddef.h>\n#include <elf.h>"
  emit "Elf32_Ehdr" (Field.slots UInt32) (Field.record UInt32).defaultLayout
  emit "Elf64_Ehdr" (Field.slots UInt64) (Field.record UInt64).defaultLayout
  emit "Elf64_Phdr" Kind.program.slots Kind.program.record.defaultLayout
  emit "Elf64_Shdr" Kind.sectionHeader.slots Kind.sectionHeader.record.defaultLayout
