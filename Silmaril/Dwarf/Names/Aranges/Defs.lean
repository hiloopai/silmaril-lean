module

public import Silmaril.Dwarf.Names.Index.Grammar
public import Silmaril.Dwarf.Names.Defs
public import Silmaril.Dwarf.Info.Defs

/-! # Explicit DWARF 4/5 address lookup sets (§6.1.2, v4 §7.20, v5 §7.21) -/

@[expose] public section
namespace Silmaril.Dwarf.Names.Aranges
open Wire
open Index (Rule)

structure Header where
  format : Format
  unit : Nat
  addressSize : Nat
  segmentSize : Nat
  deriving DecidableEq, Repr

def Header.stride (h : Header) : Nat := h.segmentSize + 2 * h.addressSize

def Header.size (h : Header) : Nat := h.format.lengthSize + 2 + h.format.offsetSize + 2

/-- Align from the beginning of this set, including its initial length. -/
def Header.padding (h : Header) : Nat :=
  let n := h.size % h.stride
  if n = 0 then 0 else h.stride - n

structure Item where
  segment : Nat
  start : Nat
  size : Nat
  deriving DecidableEq, Repr

def terminal : Item := ⟨0, 0, 0⟩

def Item.Valid (h : Header) (x : Item) : Prop :=
  0 < x.size ∧ x.start + x.size ≤ 256 ^ h.addressSize
  deriving Decidable

structure Table where
  header : Header
  items : List Item
  deriving DecidableEq, Repr

/-- Includes the all-zero terminator and internal header padding. -/
def Table.size (t : Table) : Nat :=
  t.header.size + t.header.padding + (t.items.length + 1) * t.header.stride

/-- Header fields after the initial length. Arbitrary padding octets. -/
def Header.Fields (e : Endian) (h : Header) (c rest : Cursor) : Prop :=
  0 < h.addressSize ∧ ∃ a b d z gap,
    Field e 2 c 2 a ∧ Field e h.format.offsetSize a h.unit b ∧
    Field e 1 b h.addressSize d ∧ Field e 1 d h.segmentSize z ∧
    Partition z gap rest h.padding

/-- At width zero the segment field consumes nothing and denotes zero. -/
def Item.Fields (e : Endian) (h : Header) (x : Item) (c rest : Cursor) : Prop :=
  ∃ a b, Field e h.segmentSize c x.segment a ∧
    Field e h.addressSize a x.start b ∧ Field e h.addressSize b x.size rest

/-- A finite sequence of nonempty intervals ending in exactly one zero tuple. -/
inductive Run (e : Endian) (h : Header) : Cursor → List Item → Cursor → Prop
  | stop {c d} : terminal.Fields e h c d → Run e h c [] d
  | next {c d z x xs} : x.Fields e h c d → x.Valid h → Run e h d xs z → Run e h c (x :: xs) z

/-- The declared payload is exhausted. No field or tuple crosses its boundary. -/
def Encodes (e : Endian) (c : Cursor) (t : Table) (rest : Cursor) : Prop :=
  ∃ n mid payload first stop, LengthFields e t.header.format c n mid ∧
    Partition mid payload rest n ∧ t.header.Fields e payload first ∧
    Run e t.header first t.items stop ∧ stop.pos = stop.limit

def header (e : Endian) (f : Format) : Rule Header := do
  let version ← .fixed e 2
  if version ≠ 2 then .fail (.unsupported "address table version") else
    let unit ← .fixed e f.offsetSize
    let width ← .fixed e 1
    let seg ← .fixed e 1
    if width = 0 then .fail (.malformed "zero address size") else
      let h := Header.mk f unit width seg
      let _ ← .slice h.padding
      return h

def tuple (e : Endian) (h : Header) : Rule Item := do
  let seg ← .fixed e h.segmentSize
  let start ← .fixed e h.addressSize
  let size ← .fixed e h.addressSize
  return ⟨seg, start, size⟩

def item (e : Endian) (h : Header) : Rule (Option Item) := do
  let x ← tuple e h
  if x = terminal then return none
  if x.Valid h then return some x
  .fail (.malformed "empty or wrapping address range")

def body (e : Endian) (f : Format) : Rule Table := do
  let h ← header e f
  let xs ← .series (item e h)
  return ⟨h, xs⟩

/-- Opt-in reader of one v2 .debug_aranges set. Accepts positive address
widths and all selector widths representable by the header octets. -/
def read (e : Endian) : Parser Table := (Index.framed e (body e)).parser

end Silmaril.Dwarf.Names.Aranges
