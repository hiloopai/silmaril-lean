module

public import Silmaril.Elf.Staged.Defs
public import Silmaril.Formats.Category.Parser.Partition.Json
public import Silmaril.Formats.ELF.Category.Defs

/-! # Byte partitions for the staged ELF64 reader

The primary partition gives structural tables precedence over sections. Where two
sections overlap, the lower file offset wins, with table order breaking ties. All
original descriptors remain available as overlapping overlays. -/

public section

namespace Silmaril.Elf.Staged.Partition
open Formats Formats.ParseTree Formats.ELF
open Lean (toJson)
open PartitionedParser (Packed)

structure ElfTag where
  info : TagInfo

private def tag (kind name : String) (coverage : Coverage) (attributes : Option Lean.Json := none) : ElfTag :=
  ⟨⟨kind, name, coverage, attributes⟩⟩

def rootTag : ElfTag := tag "elf" "ELF file" .structural

private def chunkTag : ElfTag := tag "group" "Consecutive regions" .structural

private def textName (n : NameBytes) : String := String.ofList (n.map fun b => Char.ofNat b.toNat)

private def clip (size off len : Nat) : Silmaril.Span.Absolute :=
  ⟨min size off, min size (off + len) - off⟩

private def headerJson (h : Header) : Lean.Json := Lean.Json.mkObj [
  ("type", toJson h.fileType), ("machine", toJson h.machine), ("entry", toJson h.entry),
  ("flags", toJson h.flags), ("ehsize", toJson h.headerSize),
  ("phoff", toJson h.programOffset), ("phnum", toJson h.programCount),
  ("phentsize", toJson h.programEntrySize), ("shoff", toJson h.sectionOffset),
  ("shnum", toJson h.sectionCount), ("shentsize", toJson h.sectionEntrySize),
  ("shstrndx", toJson h.sectionNameIndex)]

private def segmentView (size index : Nat) (p : ProgramHeader) : Overlay :=
  ⟨"segment", if p.kind == 1 then "PT_LOAD" else s!"Segment {index}",
    clip size p.offset p.fileSize, some (Lean.Json.mkObj [
      ("index", toJson index), ("p_type", toJson p.kind), ("vaddr", toJson p.virtualAddress),
      ("paddr", toJson p.physicalAddress), ("flags", toJson p.flags),
      ("mem_length", toJson p.memorySize), ("align", toJson p.alignment)])⟩

private def sectionView (size index : Nat) (s : Sec) : Overlay :=
  let h := s.header
  ⟨"section", textName s.name, clip size s.span.off (if h.kind == 0 then 0 else s.span.len), some (Lean.Json.mkObj [
    ("shndx", toJson index), ("sh_type", toJson h.kind), ("vaddr", toJson h.address),
    ("flags", toJson h.flags), ("mem_length", toJson h.size), ("nobits", toJson (h.kind == 8)),
    ("link", toJson h.link), ("info", toJson h.info), ("align", toJson h.alignment),
    ("entsize", toJson h.entrySize)])⟩

private def symbolView (layout : Layout) (size : Nat) (table : String) (s : ObjectSymbol)
    (index : Nat) : Overlay :=
  let raw := s.raw
  let span := ((layout.sections[raw.sectionIndex]?).bind fun entry => do
    guard (entry.span.len > 0)
    let base := if layout.header.fileType == 1 then 0 else entry.header.address
    guard (base ≤ raw.value && raw.value - base < entry.span.len)
    let rel := raw.value - base
    return clip size (entry.span.off + rel) (min raw.size (entry.span.len - rel))).getD ⟨0, 0⟩
  ⟨"symbol", textName s.name, span, some (Lean.Json.mkObj [
    ("table", toJson table), ("index", toJson index), ("vaddr", toJson raw.value),
    ("mem_length", toJson raw.size), ("shndx", toJson raw.sectionIndex),
    ("info", toJson raw.info), ("other", toJson raw.other)])⟩

private def wire (bytes : Formats.Bytes) (off stop : Nat) : List UInt8 :=
  (bytes.data.extract off stop).data.toList

private def gap (bytes : Formats.Bytes) (off stop : Nat) : Packed ElfTag :=
  let data := wire bytes off stop
  let info := if data.all (· == 0) then tag "padding" "Zero padding" .zeroPad
    else tag "gap" "Unclaimed bytes" .nonzeroGap
  pack info data

private def structuralViews (size : Nat) (h : Header) : List Overlay :=
  [⟨"elf_header", "ELF header", clip size 0 h.headerSize, none⟩,
   ⟨"program_header_table", "Program header table",
      clip size h.programOffset (h.programEntrySize * h.programCount), none⟩,
   ⟨"section_header_table", "Section header table",
      clip size h.sectionOffset (h.sectionEntrySize * h.sectionCount), none⟩]

private def primary (bytes : Formats.Bytes) (tables sections : List Overlay) : Packed ElfTag :=
  Id.run do
    -- Subtract the structural tables from each section before choosing among sections.
    let mut rows := tables.toArray
    for entry in sections do
      let mut spans := [entry.span]
      for table in tables do
        spans := spans.flatMap fun s =>
          if table.span.length == 0 || s.stop ≤ table.span.start || table.span.stop ≤ s.start
          then [s]
          else [⟨s.start, table.span.start - s.start⟩, ⟨table.span.stop, s.stop - table.span.stop⟩]
      for span in spans do
        rows := rows.push { entry with span }
    let ordered := (rows.toList.filter (fun r => r.span.length > 0)).mergeSort
      (fun a b => a.span.start ≤ b.span.start)
    let mut pos := 0
    let mut parts := #[]
    for row in ordered do
      let start := max pos row.span.start
      if start < row.span.stop then
        if pos < start then parts := parts.push (gap bytes pos start)
        let coverage := if row.kind == "section" then Coverage.opaque else .structural
        parts := parts.push (pack (tag row.kind row.name coverage row.attributes) (wire bytes start row.span.stop))
        pos := row.span.stop
    if pos < bytes.length then parts := parts.push (gap bytes pos bytes.length)
    return .group rootTag chunkTag parts

abbrev LayoutAst := Packed ElfTag × (Layout × Details)

/-- The ELF-like region view uses the checked tree width to clip declared
file-backed section spans. Their overlaps are preserved. -/
@[expose] def regions (ast : LayoutAst) : List (Located Nat) :=
  (ELF.sectionRegions Sec.header ast.2.1.sections).map fun r =>
    ⟨r.kind, ⟨min ast.1.width r.span.start, min ast.1.width (max r.span.start r.span.stop)⟩⟩

def decode (bytes : Formats.Bytes) : Option LayoutAst := do
  let src := fastRead bytes.data
  let layout ← readLayout.run src
  let tables := structuralViews bytes.length layout.header
  let sections := layout.sections.zipIdx.map fun (s, i) => sectionView bytes.length i s
  let mut views := (layout.phdrs.zipIdx.map fun (p, i) => segmentView bytes.length i p).toArray
  views := views ++ sections.toArray ++ tables.toArray
  let mut morphisms := #[]
  if let some (_, edge) := observe bytes 0 ⟨0, min bytes.length layout.header.headerSize⟩
      "ELF" "Header" "Read ELF64 header" (fun b => Parse.header.run (fastRead b.data)) then
    morphisms := morphisms.push edge
  for ((s, i), entry) in layout.sections.zipIdx.zip sections do
    if entry.span.length > 0 then
      let target := if s.header.kind == SHT_SYMTAB || s.header.kind == SHT_DYNSYM
        then "SymbolTableSlice" else "SectionPayload"
      if let some (_, edge) := observe bytes 0 entry.span "ELF" target s!"{i}: {entry.name}" some then
        morphisms := morphisms.push edge
    if s.header.kind == SHT_SYMTAB || s.header.kind == SHT_DYNSYM then
      -- Symbol names can depend on a separate string table in the same ELF.
      if let some (.symbols _ symbols) := (Parse.body layout.shs s.header).run src then
        views := views ++ (symbols.zipIdx.map fun (sym, j) =>
          symbolView layout bytes.length entry.name sym j).toArray
  return (primary bytes tables sections, (layout, ⟨views, morphisms, some (headerJson layout.header), #[]⟩))

end Silmaril.Elf.Staged.Partition
