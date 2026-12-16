module

public import Silmaril.Dwarf.Bindings.Projection.Defs

/-! # Bind a checked DIE to the DWARF location and range section readers -/

@[expose] public section
namespace Silmaril.Dwarf.Bindings

/-- Relocated little-endian sections. For v5 the cursor starts at the selected
contribution header. Positions and base offsets are always section-relative. -/
structure SectionInputs where
  cursor : Info.UnitId → Wire.Section → Result Wire.Cursor
  string : Info.Target → Info.Attribute → Result String := fun _ _ => .error .unsupported
  typeAt : Info.UnitId → Nat → Option Location.IntegerType := fun _ _ => none

namespace SectionInputs

/-- Use Info's string and string-offset readers, rejecting non-UTF-8 names. -/
def name (ctx : Info.Context) (t : Info.Target) (a : Info.Attribute) : Result String := do
  let bs ← (ctx.string t.owner a).mapError Projection.problem
  match String.fromUTF8? ⟨bs.toArray⟩ with
  | none => throw .unsupported
  | some text => return text

/-- For a single address/list contribution per section. Override `cursor` to
select a later v5 contribution without rebasing positions. -/
def ofSections (cat : Info.Catalog) (sections : Nat → Info.Sections) : SectionInputs where
  cursor id sectionId :=
    match sections id.objectId sectionId with
    | some bytes => .ok (.ofBytes bytes)
    | none => .error .unavailable
  string := name ⟨cat, sections, .little⟩

/-- Retain the distinction between unsupported syntax, missing evidence and bad encoding. -/
def problem : Location.DecodeError → Problem
  | .unsupportedOp _ | .unsupportedEntry | .unsupportedStack | .unsupportedListOp _
  | .segmented | .tooLong => .unsupported
  | .noAddress _ | .noType _ | .missingBase => .unavailable
  | _ => .invalid

def version : Info.Version → Location.Version
  | .v4 => .v4
  | .v5 => .v5

def size : Nat → Result Location.Size
  | 1 => .ok .byte
  | 2 => .ok .half
  | 4 => .ok .word
  | 8 => .ok .double
  | _ => .error .unsupported

/-- Load the CU's address table if it declares DW_AT_addr_base. -/
def context (src : SectionInputs) (u : Info.DebugUnit) : Result Location.Context := do
  let h := u.header
  let width ← size h.addressSize
  let ctx : Location.Context :=
    { version := version h.version, size := width, typeAt := src.typeAt h.id }
  let some a := u.root.attribute 0x73 | return ctx
  let base ← Projection.number a
  let bytes ← src.cursor h.id .addr
  let (loaded, _) ← ((Location.readAddresses ctx ⟨.addr, base⟩) bytes).mapError problem
  return loaded

/-- Direct DW_FORM_addr or DW_FORM_addrx/addrx1–4. -/
def address (ctx : Location.Context) (a : Info.Attribute) : Result Nat := do
  let n ← Projection.number a
  if a.form = 1 then return n
  unless ctx.version = .v5 ∧ a.form ∈ [0x1b, 0x29, 0x2a, 0x2b, 0x2c] do throw .unsupported
  let some pc := ctx.addr n | throw .unavailable
  return pc

/-- A missing CU low PC supplies no base for relative list entries. -/
def initial (ctx : Location.Context) (u : Info.DebugUnit) : Result (Option Nat) :=
  match u.root.attribute 0x11 with
  | none => .ok none
  | some a => (address ctx a).map some

/-- DW_FORM_sec_offset or indexed entries with an explicit CU offset-array base. -/
def listRef (u : Info.DebugUnit) (kind : Location.ListKind) (a : Info.Attribute) :
    Result Location.ListRef := do
  let ver := version u.header.version
  let sectionId := kind.sectionId ver
  let n ← Projection.number a
  if a.form = 0x17 then return .direct ⟨sectionId, n⟩
  let (form, base) := if kind = .locations then (0x22, 0x8c) else (0x23, 0x74)
  unless ver = .v5 ∧ a.form = form do throw .unsupported
  let some b := u.root.attribute base | throw .unavailable
  return .indexed ⟨sectionId, ← Projection.number b⟩ n

/-- Use the same context for scope lists and variable locations. -/
def ranges (src : SectionInputs) (t : Info.Target) (a : Info.Attribute) : Result Ranges := do
  let ctx ← src.context t.owner
  let ref ← listRef t.owner .ranges a
  let bytes ← src.cursor t.owner.header.id (Location.ListKind.ranges.sectionId ctx.version)
  let base ← initial ctx t.owner
  let rs ← (Location.decodeRanges ctx bytes ref base).mapError problem
  return rs.map (fun s => ⟨s.lo, s.hi⟩)

def tables (src : SectionInputs) : LocalTables where
  address t a := do address (← src.context t.owner) a
  string := src.string
  ranges := src.ranges

/-- Select the expression bytes or list referenced by a concrete location attribute. -/
def claim (src : SectionInputs) (t : Info.Target) (a : Info.Attribute) :
    Result Location.Claim :=
  if a.name ≠ 2 then .error .unsupported
  else if a.form = 0x18 then
    match a.value with
    | .octets bs => .ok (.expr bs)
    | _ => .error .invalid
  else do
    let ref ← listRef t.owner .locations a
    let sectionId := Location.ListKind.locations.sectionId (version t.owner.header.version)
    return .list (← src.cursor t.owner.header.id sectionId) ref

def storage (src : SectionInputs) (t : Info.Target) (a : Info.Attribute) :
    Result Location.Locations := do
  let c ← src.claim t a
  let ctx ← src.context t.owner
  let base ← initial ctx t.owner
  (c.resolve ctx base).mapError problem

end SectionInputs
end Silmaril.Dwarf.Bindings
end
