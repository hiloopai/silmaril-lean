module

public import Silmaril.Dwarf.Wire.Defs

/-! # DWARF lookup accelerators and independent lookup validation -/

@[expose] public section
namespace Silmaril.Dwarf.Names
open Wire

/-- A name, its compilation unit's section offset and a unit-relative DIE offset. -/
structure Symbol where
  name : List UInt8
  unit : Nat
  die : Nat
  deriving DecidableEq, Repr

/-- One flat address interval owned by a unit. -/
structure Range where
  unit : Nat
  start : Nat
  size : Nat
  deriving DecidableEq, Repr

def Range.contains (r : Range) (pc : Nat) : Prop :=
  r.start ≤ pc ∧ pc < r.start + r.size
  deriving Decidable

/-- Preserve ambiguity. A name can identify more than one DIE. -/
def lookupName (symbols : List Symbol) (name : List UInt8) : List Symbol :=
  symbols.filter fun s => s.name == name

def lookupAddress (ranges : List Range) (pc : Nat) : List Nat :=
  (ranges.filter fun r => decide (r.contains pc)).map Range.unit

/-- Set equality ignores order and multiplicity. Supply independently selected
compiler symbols or code ranges for the same object and indexed subset. -/
def Agrees {α : Type} (actual expected : List α) : Prop :=
  ∀ x, x ∈ actual ↔ x ∈ expected

def validate {α : Type} [DecidableEq α] (actual expected : List α) : Bool :=
  actual.all (fun x => decide (x ∈ expected)) && expected.all (fun x => decide (x ∈ actual))

/-- Read exactly one contribution, without consuming subsequent contributions. -/
def inSet {α : Type} (e : Endian) (parse : Format → Parser α) : Parser α := do
  let (fmt, body) ← field (contribution e)
  let (a, endPos) ← liftM ((parse fmt).run body)
  unless endPos.remaining == 0 do throw (.malformed "trailing data")
  return a

def publicEntries (e : Endian) (fmt : Format) (unit size : Nat) :
    Nat → List Symbol → Parser (List Symbol)
  | 0, _ => throw (.malformed "missing public name terminator")
  | k + 1, acc => do
    let die ← field (uint e fmt.offsetSize)
    if die == 0 then return acc.reverse
    unless die < size do throw (.malformed "DIE outside unit")
    let name ← field zbytes
    publicEntries e fmt unit size k (⟨name, unit, die⟩ :: acc)

/-- DWARF 4 §6.1.1 public name/type set. The CU extent is a claim of the producer. -/
def publicNames (e : Endian) : Parser (List Symbol) := inSet e fun fmt => do
  unless (← field (uint e 2)) == 2 do throw (.unsupported "public names version")
  let unit ← field (uint e fmt.offsetSize)
  let size ← field (uint e fmt.offsetSize)
  publicEntries e fmt unit size (← get).remaining []

def addressEntries (e : Endian) (width unit : Nat) :
    Nat → List Range → Parser (List Range)
  | 0, _ => throw (.malformed "missing address range terminator")
  | k + 1, acc => do
    let start ← field (address e width)
    let size ← field (uint e width)
    if start == 0 && size == 0 then return acc.reverse
    unless start + size ≤ 256 ^ width do throw (.malformed "wrapping address range")
    addressEntries e width unit k (⟨unit, start, size⟩ :: acc)

/-- DWARF 4/5 §6.1.2 .debug_aranges. Align tuples relative to this set. -/
def addressRanges (e : Endian) : Parser (List Range) := inSet e fun fmt => do
  unless (← field (uint e 2)) == 2 do throw (.unsupported "aranges version")
  let unit ← field (uint e fmt.offsetSize)
  let width ← field (uint e 1)
  unless width ∈ [1, 2, 4, 8] do throw (.unsupported "address size")
  unless (← field (uint e 1)) == 0 do throw (.unsupported "segment selector")
  let header := fmt.lengthSize + 2 + fmt.offsetSize + 2
  let align := 2 * width
  let _ ← field (take ((align - header % align) % align))
  addressEntries e width unit (← get).remaining []

/-- DWARF 5 §6.1.1 case-folded hash, restricted to ASCII by the reader. -/
def asciiHash (name : List UInt8) : Nat :=
  name.foldl (fun h b =>
    let c := b.toNat
    let folded := if 65 ≤ c ∧ c ≤ 90 then c + 32 else c
    (h * 33 + folded) % 2 ^ 32) 5381

/-- Verify an increasing sequence of contiguous bucket groups. Buckets store
one-based positions, with zero reserved for an empty bucket. -/
def bucketsOk (buckets hashes : List Nat) : Bool := Id.run do
  let n := buckets.length
  let mut first := Array.replicate n 0
  let mut previous := 0
  let mut i := 0
  for h in hashes do
    let b := h % n
    if b < previous then return false
    previous := b
    i := i + 1
    if hb : b < first.size then
      if first[b] == 0 then first := first.set b i
    else return false
  return first.toList == buckets

def numbers (e : Endian) (width count : Nat) : Parser (List Nat) := do
  let mut result := []
  for _ in [0:count] do
    result := (← field (uint e width)) :: result
  return result.reverse

/-- Accepted abbreviations have one DIE reference and optionally a flag-present
parent. Only the name, unit and DIE identity are projected. -/
structure Layout where
  code : Nat
  width : Nat

def layouts (llvm : Bool) : Nat → List Layout → Parser (List Layout)
  | 0, _ => throw (.malformed "missing abbreviation terminator")
  | k + 1, acc => do
    let code ← field uleb
    if code == 0 then return acc
    if acc.any (·.code == code) then throw (.malformed "duplicate abbreviation")
    let tag ← field uleb
    unless tag ∈ [0x02, 0x04, 0x13, 0x16, 0x17, 0x24, 0x2e, 0x34, 0x39] do
      throw (.unsupported "name index tag")
    let idx ← field uleb
    let form ← field uleb
    unless idx == 3 && (form == 0x13 || form == 0x14) do
      throw (.unsupported "expected DW_IDX_die_offset with ref4 or ref8")
    let next ← field uleb
    let arg ← field uleb
    if llvm && next == 4 && arg == 0x19 then
      let idx ← field uleb
      let form ← field uleb
      unless idx == 0 && form == 0 do throw (.unsupported "additional index attributes")
    else unless next == 0 && arg == 0 do throw (.unsupported "index attributes")
    layouts llvm k (⟨code, if form == 0x13 then 4 else 8⟩ :: acc)

def indexedEntries (e : Endian) (unit : Nat) (name : List UInt8) (table : List Layout) :
    Nat → List Symbol → Parser (List Symbol)
  | 0, _ => throw (.malformed "unterminated entry list")
  | k + 1, acc => do
    let code ← field uleb
    if code == 0 then
      if acc.isEmpty then throw (.malformed "empty entry list")
      return acc.reverse
    let some layout := table.find? (·.code == code)
      | throw (.malformed "unknown abbreviation")
    let die ← field (uint e layout.width)
    if die == 0 then throw (.malformed "null DIE offset")
    indexedEntries e unit name table k (⟨name, unit, die⟩ :: acc)

def nameAt (str : ByteArray) (pos : Nat) : Except Issue (List UInt8) := do
  let c ← (resolve (fun _ => some str) ⟨.str, pos⟩).mapError Issue.field
  let (name, _) ← (zbytes c).mapError Issue.field
  return name

/-- DWARF 5 §6.1.1 .debug_names. Restricted single-CU profile with a
contiguous entry pool in name order. LLVM0700 is an explicit opt-in. -/
def nameIndex (e : Endian) (str : ByteArray) (allowLLVM : Bool := false) :
    Parser (List Symbol) := inSet e fun fmt => do
  unless (← field (uint e 2)) == 5 do throw (.unsupported "name index version")
  unless (← field (uint e 2)) == 0 do throw (.malformed "nonzero header padding")
  let cu ← field (uint e 4)
  let localTU ← field (uint e 4)
  let foreignTU ← field (uint e 4)
  unless cu == 1 && localTU == 0 && foreignTU == 0 do throw (.unsupported "unit list")
  let bucketCount ← field (uint e 4)
  let count ← field (uint e 4)
  let tableSize ← field (uint e 4)
  let augSize ← field (uint e 4)
  unless augSize % 4 == 0 do throw (.malformed "unaligned augmentation size")
  let aug ← field (take augSize)
  unless augSize == 0 || (allowLLVM && aug.bytes == "LLVM0700".toUTF8.data.toList) do
    throw (.unsupported "name index augmentation")
  let unit ← field (uint e fmt.offsetSize)
  let buckets ← numbers e 4 bucketCount
  let hashes ← numbers e 4 (if bucketCount == 0 then 0 else count)
  let strings ← numbers e fmt.offsetSize count
  let entries ← numbers e fmt.offsetSize count
  let abbrevs ← field (take tableSize)
  let (table, endPos) ← liftM ((layouts (augSize != 0) tableSize []).run abbrevs)
  unless endPos.remaining == 0 do throw (.unsupported "abbreviation padding")
  let pool := (← get).pos
  let mut symbols := []
  let mut actual := []
  for (offset, entry) in strings.zip entries do
    unless (← get).pos == pool + entry do throw (.unsupported "nonsequential entry pool")
    let name ← liftM (nameAt str offset)
    if bucketCount != 0 then
      unless name.all (·.toNat < 128) do throw (.unsupported "non-ASCII hash")
      actual := asciiHash name :: actual
    let group ← indexedEntries e unit name table (← get).remaining []
    symbols := group.reverse ++ symbols
  unless hashes == actual.reverse && bucketsOk buckets hashes do
    throw (.malformed "inconsistent hash or bucket table")
  let padding ← field (take (← get).remaining)
  unless padding.bytes.all (· == 0) do throw (.unsupported "unused entry pool data")
  return symbols.reverse

/-- Parse one set and compare with the expected inventory before releasing it.
A mismatch returns none. A malformed or unsupported input returns an error. -/
def verified {α : Type} [DecidableEq α] (parser : Parser (List α)) (c : Cursor)
    (expected : List α) : Except Issue (Option (List α × Cursor)) :=
  (parser.run c).map fun (xs, rest) =>
    if validate xs expected then some (xs, rest) else none

end Silmaril.Dwarf.Names
end
