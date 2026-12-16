module

public import Silmaril.Dwarf.Location.Decode.Defs
public import Silmaril.Dwarf.Location.Ranges.Defs

/-! # Bounded DWARF address tables, location lists and range lists -/

@[expose] public section

namespace Silmaril.Dwarf.Location

/-- Seek within a selected table, never into its header or the next contribution. -/
def seek (c : Wire.Cursor) (pos : Nat) : Except DecodeError Wire.Cursor :=
  if h : c.pos ≤ pos ∧ pos < c.limit then
    .ok ⟨c.data, pos, c.limit, Nat.le_of_lt h.2, c.bounded.2⟩
  else .error .badIndex

/-- All three version 5 table headers begin with these fields. -/
def checkHeader (ctx : Context) : DecodeM Unit := do
  if ctx.version != .v5 || (← fixed 2) != 5 then throw .wrongVersion
  if (← fixed 1) != ctx.size.bytes then throw .badWidth
  if (← fixed 1) != 0 then throw .segmented

/-- Read an indexed slot strictly within the selected address array. -/
def addressAt (size : Size) (entries : Wire.Cursor) (i : Nat) : Option Nat := do
  let c ← (seek entries (entries.pos + i * size.bytes)).toOption
  let (x, _) ← (Wire.uint .little size.bytes c).toOption
  return x

/-- Resolve DW_AT_addr_base in one flat .debug_addr contribution. The
returned CU context uses only complete slots within this contribution. -/
def readAddresses (ctx : Context) (base : Wire.Offset) : DecodeM Context := do
  if base.sectionId != .addr then throw .wrongSection
  let (_, body) ← field (Wire.contribution .little)
  let (_, entries) ← checkHeader ctx body
  if entries.pos != base.value || entries.remaining % ctx.size.bytes != 0 then throw .badTable
  return { ctx with addr := addressAt ctx.size entries }

inductive ListKind where
  | locations | ranges
  deriving DecidableEq, Repr

def ListKind.sectionId : ListKind → Version → Wire.Section
  | .locations, .v4 => .loc
  | .locations, .v5 => .loclists
  | .ranges, .v4 => .ranges
  | .ranges, .v5 => .rnglists

/-- A view of one selected contribution. Offset entries are relative to
the start of the offset array, not the start of the contribution. -/
structure Table where
  kind : ListKind
  ctx : Context
  format : Wire.Format
  offsets : Wire.Cursor
  lists : Wire.Cursor

def readTable (ctx : Context) (kind : ListKind) : DecodeM Table := do
  let (format, body) ← field (Wire.contribution .little)
  let hdr : DecodeM Wire.Cursor := do
    checkHeader ctx
    let count ← fixed 4
    field (Wire.take (count * format.offsetSize))
  let (offsets, lists) ← hdr body
  return ⟨kind, ctx, format, offsets, lists⟩

inductive ListRef where
  | direct (offset : Wire.Offset)
  | indexed (base : Wire.Offset) (index : Nat)

def Table.resolve (t : Table) (ref : ListRef) : Except DecodeError Wire.Cursor := do
  let sectionId := t.kind.sectionId .v5
  match ref with
  | .direct off =>
    if off.sectionId != sectionId then throw .wrongSection
    seek t.lists off.value
  | .indexed base i =>
    if base.sectionId != sectionId then throw .wrongSection
    if base.value != t.offsets.pos then throw .badTable
    let c ← seek t.offsets (base.value + i * t.format.offsetSize)
    let (delta, _) ← fixed t.format.offsetSize c
    seek t.lists (base.value + delta)

/-- A direct section offset or the indexed slot's exact wire digits. -/
def Table.Targets (t : Table) (ref : ListRef) (pos : Nat) : Prop :=
  match ref with
  | .direct off => off.sectionId = t.kind.sectionId .v5 ∧ pos = off.value
  | .indexed base i =>
    base.sectionId = t.kind.sectionId .v5 ∧ base.value = t.offsets.pos ∧
      ∃ c delta rest, c.data = t.offsets.data ∧ c.limit = t.offsets.limit ∧
        c.pos = base.value + i * t.format.offsetSize ∧
        Wire.Field .little t.format.offsetSize c delta rest ∧ pos = base.value + delta

/-- Normalize the two different v5 opcode tables only after testing the list kind. -/
inductive Entry where
  | stop
  | base (address : Nat)
  | bounded (lo hi : Nat)
  | defaultLoc

def relative (base : Option Nat) (lo hi : Nat) : DecodeM Entry := do
  let some b := base | throw .missingBase
  return .bounded (b + lo) (b + hi)

def readEntry (ctx : Context) (kind : ListKind) (base : Option Nat) : DecodeM Entry := do
  let address := fixed ctx.size.bytes
  if ctx.version == .v4 then
    let a ← address
    let b ← address
    if a == 0 && b == 0 then return .stop
    if a == ctx.size.modulus - 1 then return .base b
    relative base a b
  else
    let tag ← fixed 1
    match tag with
    | 0 => return .stop
    | 1 => return .base (← ctx.indexed)
    | 2 => return .bounded (← ctx.indexed) (← ctx.indexed)
    | 3 =>
      let a ← ctx.indexed
      return .bounded a (a + (← unsigned))
    | 4 => relative base (← unsigned) (← unsigned)
    | _ =>
      if kind == .locations && tag == 5 then return .defaultLoc
      let k := if kind == .locations then tag - 1 else tag
      match k with
      | 5 => return .base (← address)
      | 6 => return .bounded (← address) (← address)
      | 7 =>
        let a ← address
        return .bounded a (a + (← unsigned))
      | _ => throw (.unsupportedListOp tag)

def readPayload (ctx : Context) : DecodeM Description := do
  let len ← if ctx.version == .v4 then fixed 2 else unsigned
  let block ← field (Wire.take len)
  readDescription ctx block

/-- Reversed and wrapping spans are errors. Equal endpoints describe no PCs. -/
def checkedSpan (size : Size) (lo hi : Nat) : Except DecodeError Span :=
  if lo ≤ hi ∧ hi < size.modulus then .ok ⟨lo, hi⟩ else .error .badRange

/-- The optional default must immediately precede the end-of-list code. -/
def readDefault (ctx : Context) : DecodeM Description := do
  let d ← readPayload ctx
  let next ← fixed 1
  if next == 5 then throw .duplicateDefault
  if next != 0 then throw .misplacedDefault
  return d

/-- Require a terminator within the supplied slice. In particular, a location
list never consumes expression bytes from the following contribution. -/
def readLocations (ctx : Context) (initial : Option Nat) : DecodeM Locations := do
  go (← get).remaining initial []
where
  go : Nat → Option Nat → List Binding → DecodeM Locations
    | 0, _, _ => throw (.wire .truncated)
    | fuel + 1, base, entries => do
      match ← readEntry ctx .locations base with
      | .stop => return ⟨entries.reverse, none⟩
      | .base a => go fuel (some a) entries
      | .defaultLoc => return ⟨entries.reverse, some (← readDefault ctx)⟩
      | .bounded lo hi =>
        let r ← checkedSpan ctx.size lo hi
        let d ← readPayload ctx
        go fuel base (if lo < hi then Binding.mk r d :: entries else entries)

/-- Read absolute nonempty spans, preserving the producer order. -/
def readSpans (ctx : Context) (initial : Option Nat) : DecodeM (List Span) := do
  go (← get).remaining initial []
where
  go : Nat → Option Nat → List Span → DecodeM (List Span)
    | 0, _, _ => throw (.wire .truncated)
    | fuel + 1, base, ranges => do
      match ← readEntry ctx .ranges base with
      | .stop => return ranges.reverse
      | .base a => go fuel (some a) ranges
      | .bounded lo hi =>
        let r ← checkedSpan ctx.size lo hi
        go fuel base (if lo < hi then r :: ranges else ranges)
      | .defaultLoc => throw .wrongSection

/-- In v5 start the cursor at the contribution header. In v4 pass the
section slice. The CU's initial list base is supplied separately. -/
def listStart (ctx : Context) (kind : ListKind) (sectionBytes : Wire.Cursor)
    (ref : ListRef) : Except DecodeError Wire.Cursor := do
  if ctx.version == .v5 then
    let (t, _) ← readTable ctx kind sectionBytes
    t.resolve ref
  else
    let .direct off := ref | throw .wrongVersion
    if off.sectionId != kind.sectionId .v4 then throw .wrongSection
    seek sectionBytes off.value

/-- Location ranges may overlap, but every retained range is nonempty and in bounds. -/
def ValidLocations (size : Size) (ls : Locations) : Prop :=
  ∀ b ∈ ls.entries, b.range.lo < b.range.hi ∧ b.range.hi < size.modulus

def decodeLocations (ctx : Context) (sectionBytes : Wire.Cursor) (ref : ListRef)
    (initial : Option Nat) : Except DecodeError Locations := do
  let c ← listStart ctx .locations sectionBytes ref
  return (← readLocations ctx initial c).1

def decodeRanges (ctx : Context) (sectionBytes : Wire.Cursor) (ref : ListRef)
    (initial : Option Nat) : Except DecodeError (List Span) := do
  let c ← listStart ctx .ranges sectionBytes ref
  let (rs, _) ← readSpans ctx initial c
  if validRanges ctx.size rs then return rs else throw .overlappingRanges

/-- The caller supplies an expression or a reference in a selected section.
For v5 the cursor starts at the header of the selected contribution. -/
inductive Claim where
  | expr (bytes : List UInt8)
  | list (sectionBytes : Wire.Cursor) (ref : ListRef)

def Claim.resolve (claim : Claim) (ctx : Context) (initial : Option Nat) :
    Except DecodeError Locations :=
  match claim with
  | .expr bs => (decodeExpression ctx bs).map Locations.single
  | .list c ref => decodeLocations ctx c ref initial

/-- Lower both DIE attributes once. Reuse the resulting plan for multiple PCs. -/
def decodePlan (ctx : Context) (initial : Option Nat) (frame localClaim : Claim) :
    Except DecodeError Plan := do
  return ⟨ctx.size, ← frame.resolve ctx initial, ← localClaim.resolve ctx initial⟩

end Silmaril.Dwarf.Location
