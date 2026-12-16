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

/-- Flat queries use none. A selector of zero on a segmented target
is a distinct coordinate. Intervals exclude the upper endpoint. -/
def Item.Covers (x : Item) (segWidth : Nat) (seg : Option Nat) (pc : Nat) : Prop :=
  seg = (if segWidth = 0 then none else some x.segment) ∧ x.start ≤ pc ∧ pc < x.start + x.size
  deriving Decidable

/-- Keep all hits, including overlaps. This is an accelerator for
finding candidate units, not a DIE or an instruction lookup. -/
def Table.lookup (t : Table) (seg : Option Nat) (pc : Nat) : List Item :=
  t.items.filter fun x => decide (x.Covers t.header.segmentSize seg pc)

/-- Independently selected CU and expected ranges in that target address space. -/
structure Inventory where
  owner : Info.UnitId
  segmentSize : Nat
  items : List Item
  deriving DecidableEq, Repr

/-- A restricted ownership check for ordinary or skeleton units in .debug_info. -/
def Corresponds (obj : Nat) (h : Header) (u : Info.DebugUnit) (want : Inventory) : Prop :=
  want.owner = ⟨obj, .info, h.unit⟩ ∧ h.segmentSize = want.segmentSize ∧
    u.header.id = want.owner ∧ u.header.addressSize = h.addressSize ∧
    u.header.kind.number ∈ [1, 4]
  deriving Decidable

/-- Inventory equality compares descriptor values as a set. -/
def Correct (p : Info.Profile) (cat : Info.Catalog) (obj : Nat) (t : Table)
    (want : Inventory) : Prop :=
  (∃ u, Info.Selected cat.units (·.header.id == want.owner) u ∧
    Corresponds obj t.header u want ∧ u.WellFormed p) ∧ Agrees t.items want.items

/-- Use after reading. This check alone has no byte grammar premise. -/
def check (p : Info.Profile) (cat : Info.Catalog) (obj : Nat) (t : Table)
    (want : Inventory) : Except Info.Error Unit :=
  match Info.select "aranges unit" cat.units (·.header.id == want.owner) with
  | .error err => .error err
  | .ok u =>
    if Corresponds obj t.header u want ∧ u.check p = true ∧ validate t.items want.items = true
    then .ok () else .error (.mismatch "aranges ownership or inventory")

/-- Parse one bounded set and check its owner and independent inventory.
Grammar errors and linkage or inventory errors use distinct constructors. -/
def readChecked (e : Endian) (c : Cursor) (p : Info.Profile) (cat : Info.Catalog)
    (obj : Nat) (want : Inventory) : Except (Issue ⊕ Info.Error) (Table × Cursor) :=
  match (read e).run c with
  | .error err => .error (.inl err)
  | .ok (t, d) =>
    match check p cat obj t want with
    | .error err => .error (.inr err)
    | .ok () => .ok (t, d)

/-- Consecutive address sets, one per selected inventory in section
order. Completion requires the exact end of the supplied slice. -/
inductive Complete (e : Endian) (p : Info.Profile) (cat : Info.Catalog) (obj : Nat) :
    Cursor → List Inventory → List Table → Prop
  | done {c} : c.pos = c.limit → Complete e p cat obj c [] []
  | next {c d t want ws ts} : Encodes e c t d → Correct p cat obj t want →
      Complete e p cat obj d ws ts → Complete e p cat obj c (want :: ws) (t :: ts)

/-- Start with Cursor.ofBytes for a whole .debug_aranges section.
A missing or extra set fails, including for an empty inventory. -/
def checkSection (e : Endian) (p : Info.Profile) (cat : Info.Catalog) (obj : Nat)
    (c : Cursor) : List Inventory → Except (Issue ⊕ Info.Error) (List Table)
  | [] => if c.pos = c.limit then .ok [] else .error (.inr (.mismatch "extra aranges bytes"))
  | want :: ws =>
    match readChecked e c p cat obj want with
    | .error err => .error err
    | .ok (t, d) => (checkSection e p cat obj d ws).map (t :: ·)

/-- Return each matching set's candidate CU. Several units can own
ranges at the same address. Use on the result of checkSection. -/
def candidates (obj : Nat) (ts : List Table) (seg : Option Nat) (pc : Nat) : List Info.UnitId :=
  (ts.filter fun t => !((t.lookup seg pc).isEmpty)).map fun t => ⟨obj, .info, t.header.unit⟩

end Silmaril.Dwarf.Names.Aranges
