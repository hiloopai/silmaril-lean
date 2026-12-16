module

public import Silmaril.Dwarf.Wire.Defs

/-! # DWARF 5 §§7.4 and 7.34 table layout checks -/

@[expose] public section
namespace Silmaril.Dwarf.Tables
open Wire

/-- Whole table in section coordinates, including its header. -/
structure Extent where
  start : Nat
  stop : Nat
  deriving DecidableEq, Repr

def Extent.contains (t : Extent) (i : Nat) : Bool :=
  decide (t.start ≤ i ∧ i < t.stop)

/-- Exact tiling of a half-open interval by nonempty, ordered tables. -/
inductive Tiling : Nat → Nat → List Extent → Prop where
  | empty (i) : Tiling i i []
  | next {a b z ts} : a < b → Tiling b z ts → Tiling a z (⟨a, b⟩ :: ts)

def contiguousFrom (start stop : Nat) : List Extent → Bool
  | [] => start == stop
  | t :: ts =>
    t.start == start && decide (t.start < t.stop) && contiguousFrom t.stop stop ts

/-- Use the complete list of tables in one section. No leading, inter-table
or trailing padding is allowed by this checker. -/
def contiguous (size : Nat) (tables : List Extent) : Bool :=
  contiguousFrom 0 size tables

/-- Pass only the table formats that must agree with one unit. Different
units in the same section can have different formats. -/
def consistent (unit : Format) (referenced : List Format) : Bool :=
  referenced.all (· == unit)

/-- The body excludes only the initial length field. It shares the input array. -/
structure Block where
  format : Format
  body : Cursor

/-- Rewind a scanned block to its own initial length, retaining its exclusive end. -/
def Block.whole (b : Block) : Cursor :=
  ⟨b.body.data, b.body.pos - b.format.lengthSize, b.body.limit,
    Nat.le_trans (Nat.sub_le ..) b.body.bounded.1, b.body.bounded.2⟩

def Block.extent (b : Block) : Extent := ⟨b.whole.pos, b.whole.limit⟩

/-- Grammar of a complete run of initial-length-prefixed contributions. -/
inductive Blocks (e : Endian) : Cursor → List Block → Prop where
  | done {c} : c.pos = c.limit → Blocks e c []
  | next {c f body mid rest ts} :
    LengthFields e f c body.remaining mid → Partition mid body rest body.remaining →
    Blocks e rest ts → Blocks e c (⟨f, body⟩ :: ts)

/-- The byte count bounds the number of steps, even for empty bodies. -/
def scanFrom (e : Endian) (c : Cursor) (acc : List Block) : Nat → Except Error (List Block)
  | 0 => if c.pos = c.limit then .ok acc.reverse else .error .truncated
  | n + 1 =>
    if c.pos = c.limit then .ok acc.reverse
    else match contribution e c with
      | .error err => .error err
      | .ok ((f, body), rest) => scanFrom e rest (⟨f, body⟩ :: acc) n

/-- Read every contribution in this slice. Never return a partial list. -/
def scan (e : Endian) (c : Cursor) : Except Error (List Block) :=
  scanFrom e c [] c.remaining

inductive Target where
  | start | body
  deriving DecidableEq, Repr

/-- A start reference names the first byte of the length field. A body
reference names an actual byte after the length field. -/
def Target.matches (t : Target) (i : Nat) (b : Block) : Bool :=
  match t with
  | .start => b.whole.pos == i
  | .body => decide (b.body.pos ≤ i ∧ i < b.body.limit)

inductive SelectionError where
  | field (cause : Error) | ambiguous | formatMismatch | unsupportedSection
  deriving DecidableEq, Repr

/-- Reuse the inventory from a successful scan. Require the unit's format
only for the selected contribution. -/
def select (bs : List Block) (t : Target) (i : Nat) (unit : Format) :
    Except SelectionError Block :=
  match bs.filter (t.matches i) with
  | [] => .error (.field .badOffset)
  | [b] => if b.format = unit then .ok b else .error .formatMismatch
  | _ => .error .ambiguous

/-- Ordinary DWARF 4/5 sections framed by initial lengths. -/
def lengthPrefixed (s : Section) : Bool :=
  [.info, .types, .line, .addr, .strOffsets, .loclists, .rnglists,
    .frame, .aranges, .pubnames, .pubtypes, .names].contains s

/-- Select in a length-prefixed section of one object. The caller must
choose a section with this framing and a format-dependent reference. -/
def locate (e : Endian) (sections : Section → Option ByteArray) (t : Target)
    (off : Offset) (unit : Format) : Except SelectionError Block :=
  if !lengthPrefixed off.sectionId then .error .unsupportedSection
  else match sections off.sectionId with
  | none => .error (.field .missingSection)
  | some data =>
    match scan e (.ofBytes data) with
    | .error err => .error (.field err)
    | .ok bs => select bs t off.value unit

end Silmaril.Dwarf.Tables
end
