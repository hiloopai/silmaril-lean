module

public import Silmaril.Dwarf.Line.Program
public import Silmaril.Dwarf.Tables.Defs

/-! # DWARF §§3.1, 6.2.4 and 7.4 ordinary CU to line-table linkage -/

@[expose] public section
namespace Silmaril.Dwarf.Line

/-- One relocated, ordinary object. No caller-constructed CU or line-table catalog. -/
structure Image where
  objectId : Nat
  sections : Info.Sections
  endian : Wire.Endian
  profile : Info.Profile := .standard

def Image.id (image : Image) (start : Nat) : Info.UnitId :=
  ⟨image.objectId, .info, start⟩

def Image.infoContext (image : Image) : Info.Context :=
  ⟨{ units := [] }, fun _ => image.sections, image.endian⟩

def Image.lineContext (image : Image) (u : Info.DebugUnit) (dir : Path) : Context :=
  { endian := image.endian, sections := image.sections,
    v4AddressSize := u.header.addressSize, v4CompDir := dir }

/-- Retain the actual CU and its primary source spelling. -/
structure UnitTable where
  cu : Info.DebugUnit
  name : Path
  compDir : Path
  stmtList : Nat
  table : Table

inductive LinkError where
  | info (cause : Info.Error)
  | line (cause : Error)
  | selection (cause : Tables.SelectionError)
  | unsupported (feature : String)
  | missingAttribute (code : Nat)
  | mismatch (what : String)
  deriving DecidableEq, Repr

/-- Root string evidence through Info's literal, offset or indexed byte contract. -/
def RootString (image : Image) (cu : Info.DebugUnit) (code : Nat) (bs : Path) : Prop :=
  ∃ a, cu.root.attribute code = some a ∧ Info.StringValue image.infoContext cu a bs

/-- Actual selected CU and complete coverage of the original information section. -/
def OwnsUnit (image : Image) (start : Nat) (u : Info.DebugUnit) : Prop :=
  ∃ bytes units, image.sections .info = some bytes ∧
    Info.decode image.profile image.endian image.sections image.objectId .info = .ok units ∧
    Info.Covers image.profile image.objectId .info bytes.size 0 units ∧
    Info.Selected units (fun x => x.header.id == image.id start) u ∧
    u.header.id = image.id start ∧ u.header.Encoded image.endian bytes

/-- The contribution must start on a boundary of the entire .debug_line
section. A plausible header inside another contribution cannot qualify. -/
def PointsTo (image : Image) (ut : UnitTable) : Prop :=
  ∃ data blocks b rest, image.sections .line = some data ∧
    Tables.Blocks image.endian (.ofBytes data) blocks ∧ b ∈ blocks ∧
    b.whole.pos = ut.stmtList ∧ b.format = ut.cu.header.format ∧
    Encodes (image.lineContext ut.cu ut.compDir) b.whole ut.table rest ∧ rest.remaining = 0

/-- Structural cross-section evidence. Source truth needs an independent compiler witness. -/
def Linked (image : Image) (start : Nat) (ut : UnitTable) : Prop :=
  OwnsUnit image start ut.cu ∧ ut.cu.header.kind = .compile ∧
  RootString image ut.cu 0x03 ut.name ∧ RootString image ut.cu 0x1b ut.compDir ∧
  ut.cu.root.attribute 0x10 = some ⟨0x10, 0x17, .unsigned ut.stmtList⟩ ∧
  PointsTo image ut ∧ ut.table.header.addressSize = ut.cu.header.addressSize ∧
  ut.table.header.directories[0]? = some ut.compDir

def rootString (image : Image) (u : Info.DebugUnit) (code : Nat) : Except LinkError Path :=
  match u.root.attribute code with
  | none => .error (.missingAttribute code)
  | some a => (image.infoContext.string u a).mapError .info

def stmtOffset (u : Info.DebugUnit) : Except LinkError Nat :=
  match u.root.attribute 0x10 with
  | none => .error (.missingAttribute 0x10)
  | some ⟨0x10, 0x17, .unsigned off⟩ => .ok off
  | _ => .error (.unsupported "DW_AT_stmt_list form")

/-- Select from bytes in both sections. Compilation and line versions are
independent. Address size, offset format and directory zero must agree. -/
def openUnit (image : Image) (start : Nat) : Except LinkError UnitTable := do
  let units ← (Info.decode image.profile image.endian image.sections image.objectId .info).mapError .info
  let u ← (Info.select "compilation unit" units (fun x => x.header.id == image.id start)).mapError .info
  if u.header.kind ≠ .compile then throw (.unsupported "non-ordinary CU")
  let name ← rootString image u 0x03
  let dir ← rootString image u 0x1b
  let off ← stmtOffset u
  let block ← (Tables.locate image.endian image.sections .start ⟨.line, off⟩
    u.header.format).mapError .selection
  let (t, rest) ← (decode (image.lineContext u dir) block.whole).mapError .line
  if rest.remaining = 0 ∧ t.header.addressSize = u.header.addressSize ∧
      t.header.directories[0]? = some dir then
    .ok ⟨u, name, dir, off, t⟩
  else .error (.mismatch "CU and line header")

end Silmaril.Dwarf.Line
