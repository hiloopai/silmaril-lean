module

public import Silmaril.Dwarf.Wire.Defs

/-! # DWARF 5 package indexes and contribution selection -/

@[expose] public section
namespace Silmaril.Dwarf.Package
open Wire

/-- DW_SECT identifiers in a version 5 package. Identifier 2 is reserved. -/
def sectionKind : Nat → Option Section
  | 1 => some .info
  | 3 => some .abbrev
  | 4 => some .line
  | 5 => some .loclists
  | 6 => some .strOffsets
  | 7 => some .macroInfo
  | 8 => some .rnglists
  | _ => none

/-- The caller selects the CU or TU index and supplies sections of the same package. -/
structure Entry where
  signature : Nat
  start : Offset
  size : Nat
  deriving DecidableEq, Repr

structure Slot where
  signature : Nat
  row : Nat
  deriving DecidableEq, Repr

/-- A reachable successful probe. Earlier slots must be occupied by other
signatures. This relation also works with malformed tables. -/
inductive Hit (table : Array Slot) (sig step : Nat) : Nat → Nat → Nat → Prop where
  | found {i k row} : table[i]? = some ⟨sig, row⟩ → row ≠ 0 → Hit table sig step (k + 1) i row
  | skip {i k slot row} : table[i]? = some slot → slot.row ≠ 0 → slot.signature ≠ sig →
      Hit table sig step k ((i + step) % table.size) row → Hit table sig step (k + 1) i row

def probeAux (table : Array Slot) (sig step : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | k + 1, i =>
    match table[i]? with
    | none => none
    | some slot =>
      if slot.row == 0 then none
      else if slot.signature == sig then some slot.row
      else probeAux table sig step k ((i + step) % table.size)

/-- Secondary hash for a version 5 package. The low bit is always set. -/
def stride (m sig : Nat) : Nat := (sig / 2 ^ 32 % m) ||| 1

/-- Candidate slot after i advances, before applying the stopping rule. -/
def bucket (m sig i : Nat) : Nat := (sig + i * stride m sig) % m

/-- Stop on either a matching signature or an empty slot, bounded by the table size. -/
def probe (table : Array Slot) (sig : Nat) : Option Nat :=
  let m := table.size
  let step := stride m sig
  probeAux table sig step m (sig % m)

/-- Invert and check the one-based row assignments. Re-probe every occupied slot. -/
def rowSignatures (table : Array Slot) (n : Nat) : Except Issue (Array Nat) := do
  if n > table.size then throw (.malformed "more rows than slots")
  let mut rows : Array (Option Nat) := Array.replicate n none
  for slot in table do
    if slot.row == 0 then
      unless slot.signature == 0 do throw (.malformed "nonempty unused slot")
    else
      unless probe table slot.signature == some slot.row do
        throw (.malformed "unreachable or repeated signature")
      let i := slot.row - 1
      if h : i < rows.size then
        unless rows[i].isNone do throw (.malformed "repeated row")
        rows := rows.set i (some slot.signature)
      else throw (.malformed "row outside matrix")
  rows.mapM fun
    | some sig => pure sig
    | none => throw (.malformed "missing row")

def words (e : Endian) (width count : Nat) : Parser (Array Nat) :=
  go count #[]
where
  go : Nat → Array Nat → Parser (Array Nat)
    | 0, acc => pure acc
    | n + 1, acc => do go n (acc.push (← field (uint e width)))

/-- Retain the original hash table, row order and column order for whole-index checks. -/
structure Index where
  slots : Array Slot := #[]
  rows : Array Nat := #[]
  columns : Array Section := #[]
  entries : List Entry := []
  deriving DecidableEq, Repr

/-- Read an entire version 5 .debug_cu_index or .debug_tu_index. Zero-size
cells are absent. Validate matrix dimensions before allocating tables. -/
def readMatrix (e : Endian) : Parser Index := do
  unless (← field (uint e 2)) == 5 do throw (.unsupported "package version")
  unless (← field (uint e 2)) == 0 do throw (.malformed "nonzero padding")
  let l ← field (uint e 4)
  let n ← field (uint e 4)
  let m ← field (uint e 4)
  unless (← get).remaining == 12 * m + 4 * l + 8 * l * n do
    throw (.malformed "incorrect index dimensions")
  if n == 0 && m == 0 && l == 0 then return {}
  unless 3 * n < 2 * m && m &&& (m - 1) == 0 && l > 0 do throw (.malformed "invalid table size")
  let signatures ← words e 8 m
  let ids ← words e 4 m
  let slots := signatures.zipWith Slot.mk ids
  let rows ← liftM (rowSignatures slots n)
  let mut columns := #[]
  if l > 7 then throw (.malformed "too many package columns")
  for _ in List.range l do
    let id ← field (uint e 4)
    let some s := sectionKind id | throw (.unsupported "package column")
    if columns.contains s then throw (.malformed "duplicate column")
    columns := columns.push s
  let positions ← words e 4 (l * n)
  let mut entries := []
  let mut i := 0
  for sig in rows do
    for s in columns do
      let some off := positions[i]? | throw (.malformed "missing offset")
      let size ← field (uint e 4)
      if size != 0 then entries := Entry.mk sig ⟨s, off⟩ size :: entries
      else if off != 0 then throw (.malformed "offset without size")
      i := i + 1
  return ⟨slots, rows, columns, entries.reverse⟩

/-- Original sparse-cell interface. For index-wide evidence use Index.decode. -/
def readIndex (e : Endian) : Parser (List Entry) := do
  return (← readMatrix e).entries

def candidates (entries : List Entry) (sig : Nat) (s : Section) : List Entry :=
  entries.filter fun x => x.signature == sig && x.start.sectionId == s

/-- A byte slice for exactly one cell. Absence, ambiguity and a missing
or truncated backing section are distinct outcomes. -/
def select (sections : Section → Option ByteArray) (entries : List Entry)
    (sig : Nat) (s : Section) : Except Issue (Option Cursor) :=
  match candidates entries sig s with
  | [] => .ok none
  | [x] =>
    if x.size = 0 then .error (.malformed "empty cell")
    else
      match resolve sections x.start with
      | .error err => .error (.field err)
      | .ok start =>
        match take x.size start with
        | .error err => .error (.field err)
        | .ok (body, _) => .ok (some body)
  | _ => .error (.malformed "ambiguous cell")

/-- Exact extent in the supplied package, independent of the readers. -/
def Cell (sections : Section → Option ByteArray) (x : Entry) (body : Cursor) : Prop :=
  0 < x.size ∧ sections x.start.sectionId = some body.data ∧
    body.pos = x.start.value ∧ body.limit = x.start.value + x.size

/-- Compare the selected unit with independently supplied bytes for this section. -/
def matchesBytes (sections : Section → Option ByteArray) (entries : List Entry)
    (sig : Nat) (s : Section) (expected : List UInt8) : Except Issue Bool :=
  (select sections entries sig s).map fun result =>
    match result with
    | none => false
    | some c => c.bytes == expected

end Silmaril.Dwarf.Package
end
