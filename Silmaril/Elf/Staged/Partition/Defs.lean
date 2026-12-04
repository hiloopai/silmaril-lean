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

private def isSymbolTable (sh : SectionHeader) : Bool :=
  sh.kind == SHT_SYMTAB || sh.kind == SHT_DYNSYM

private def sliceObject (sh : SectionHeader) : String :=
  if isSymbolTable sh then "SymbolTableSlice"
  else if sh.kind == SHT_STRTAB then "StringTableSlice" else "SectionPayload"

/-- Run the staged symbol reader against two independent byte slices. The reader sees
a virtual adjacent layout even if the source ELF's on-disk sections overlap. -/
private def symbolDecoder (entrySize : Nat) : DecoderParser :=
  ⟨Formats.Bytes × Formats.Bytes, List ObjectSymbol, fun (sym, strings) => do
    guard (entrySize == 24)
    let strs : SectionHeader := ⟨0, SHT_STRTAB, 0, 0, sym.length, strings.length, 0, 0, 1, 0⟩
    let source (off width : Nat) : Option Nat :=
      if off < sym.length then fastRead sym.data off width
      else fastRead strings.data (off - sym.length) width
    (Parse.records 0 24 (sym.length / 24) (Parse.symbol strs)).run source⟩

/-- The resolver square retains both input slices on the source side of its success
domain. Its total output projection selects the resolved symbol table. -/
private def readSymbolSlices (entrySize : Nat) (sym strings : Formats.Bytes) : Option (List ObjectSymbol) := do
  let decoder := symbolDecoder entrySize
  let parsed ← decoder.retainInput.parse (sym, strings)
  return decoder.toParsed.project parsed

private def sliceBytes (bytes : Formats.Bytes) (span : Silmaril.Span.Absolute) : Formats.Bytes :=
  ⟨bytes.data.extract span.start span.stop⟩

private structure Lane where
  edge : Morphism
  sectionIndex : Option Nat := none

private def outputWire (lane : Lane) : Wire :=
  ⟨lane.edge.target, lane.edge.span, "bytes", none⟩

private def headerAndSectionLanes (bytes : Formats.Bytes) (layout : Layout)
    (sections : List Overlay) : Array Lane := Id.run do
  let mut lanes := #[]
  if let some (_, edge) := observe bytes 0 ⟨0, min bytes.length layout.header.headerSize⟩
      "ELF" "Header" "Read ELF64 header" (fun b => Parse.header.run (fastRead b.data)) then
    lanes := lanes.push ⟨edge, none⟩
  for ((s, i), entry) in layout.sections.zipIdx.zip sections do
    if entry.span.length > 0 then
      if let some (_, edge) := observe bytes 0 entry.span "ELF" (sliceObject s.header)
          s!"{i}: {entry.name}" some then
        lanes := lanes.push ⟨edge, some i⟩
  return lanes

def decode (bytes : Formats.Bytes) : Option LayoutAst := do
  let src := fastRead bytes.data
  let layout ← readLayout.run src
  let tables := structuralViews bytes.length layout.header
  let sections := layout.sections.zipIdx.map fun (s, i) => sectionView bytes.length i s
  let mut views := (layout.phdrs.zipIdx.map fun (p, i) => segmentView bytes.length i p).toArray
  views := views ++ sections.toArray ++ tables.toArray
  let lanes := headerAndSectionLanes bytes layout sections
  let root : Wire := ⟨"ELF", ⟨0, bytes.length⟩, "bytes", none⟩
  let rootDiagram := ProcessDiagram.start "DecoderParser" root
  let (initial, copies) := if lanes.size > 1 then
    rootDiagram.emit .copy "DecoderParser" "Share the ELF file" root.span #[0] (lanes.map fun _ => root)
    else (rootDiagram, #[0])
  let mut diagram := initial
  let mut sectionIds : Array (Option Nat) := Array.replicate sections.length none
  for (lane, inputId) in lanes.zip copies do
    let (next, id) := diagram.unary lane.edge.kind lane.edge.label inputId (outputWire lane)
    diagram := next
    if let some i := lane.sectionIndex then
      sectionIds := sectionIds.set! i (some id)
  for ((s, i), entry) in layout.sections.zipIdx.zip sections do
    if isSymbolTable s.header then
      let linked := s.header.link
      let product := do
        let strings ← sections[linked]?
        let some si ← sectionIds[i]? | none
        let some st ← sectionIds[linked]? | none
        let strHeader ← layout.sections[linked]?
        guard (strHeader.header.kind == SHT_STRTAB && entry.span.length == s.header.size &&
          strings.span.length == strHeader.header.size)
        let symbols ← readSymbolSlices s.header.entrySize (sliceBytes bytes entry.span)
          (sliceBytes bytes strings.span)
        return (strings, si, st, symbols)
      if let some (strings, si, st, symbols) := product then
        let strWire : Wire := ⟨"StringTableSlice", strings.span, "bytes", none⟩
        let (next, copies) := diagram.emit .copy "DecoderParser" s!"Share {strings.name}"
          strings.span #[st] #[strWire, strWire]
        let kept ← copies[0]?
        let used ← copies[1]?
        sectionIds := sectionIds.set! linked (some kept)
        let span : Silmaril.Span.Absolute :=
          let lo := min entry.span.start strings.span.start
          ⟨lo, max entry.span.stop strings.span.stop - lo⟩
        diagram := (next.emit .morphism "DecoderParser" s!"Resolve symbols ({entry.name} ⊗ {strings.name})"
          span #[si, used] #[⟨"SymbolTable", entry.span, "decoded", none⟩]).1
        views := views ++ (symbols.zipIdx.map fun (sym, j) =>
          symbolView layout bytes.length entry.name sym j).toArray
      else if let some (.symbols _ symbols) := (Parse.body layout.shs s.header).run src then
        -- Retain legacy overlays for unusual section links accepted by the staged reader.
        views := views ++ (symbols.zipIdx.map fun (sym, j) =>
          symbolView layout bytes.length entry.name sym j).toArray
  let file := "Silmaril/Elf/Staged/Partition/Thms.lean"
  let axioms := ["propext", "Classical.choice", "Quot.sound"]
  let sectionWindows := (layout.sections.zip sections).filterMap fun (sec, view) =>
    if sec.header.kind == 0 || sec.header.kind == SHT_NOBITS then none else some view.span
  let theorems := #[
    theoremJson "Silmaril.Elf.Staged.Partition.decode_lossless" "parses" none [⟨0, bytes.length⟩]
      axioms "PartitionedParser.checked decode bytes = some ast → Bytes.ofList ast.1.tree.bytes = bytes"
      file 13,
    theoremJson "Silmaril.Elf.Staged.Partition.regions_bounded" "layout" (some "File-backed sections")
      sectionWindows axioms
      ("PartitionedParser.checked decode bytes = some ast → ∀ region ∈ regions ast, " ++
        "region.span.start ≤ region.span.stop ∧ region.span.stop ≤ bytes.length") file 18]
  return (primary bytes tables sections, (layout, {
    views, morphisms := lanes.map (fun lane =>
      if lane.edge.target == "StringTableSlice" then { lane.edge with target := "SectionPayload" }
      else lane.edge), header := some (headerJson layout.header),
    theorems, processDiagram := some diagram }))

end Silmaril.Elf.Staged.Partition
