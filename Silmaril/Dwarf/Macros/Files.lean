module

public import Silmaril.Dwarf.Line.Defs

/-! # Split macro file tables and compiler source identity (§6.3.3.1, issue 200602.1) -/

@[expose] public section
namespace Silmaril.Dwarf.Macros

/-- A split CU with its own header, DIE payloads and abbreviations. -/
def OwnsSplit (image : Line.Image) (start : Nat) (cu : Info.DebugUnit) : Prop :=
  ∃ bytes units dwoId, image.sections .info = some bytes ∧
    Info.Covers image.profile image.objectId .dwo bytes.size 0 units ∧
    Info.Selected units (fun u => u.header.id == ⟨image.objectId, .dwo, start⟩) cu ∧
    cu.header.kind = .splitCompile dwoId ∧ cu.header.Encoded image.endian bytes ∧
    Info.Payload.UnitBytes image.sections image.endian bytes cu

def splitCU (image : Line.Image) (start : Nat) : Except Info.Error Info.DebugUnit := do
  let us ← Info.decode image.profile image.endian image.sections image.objectId .dwo
  let cu ← Info.select "split macro CU" us (fun u => u.header.id == ⟨image.objectId, .dwo, start⟩)
  match cu.header.kind with
  | .splitCompile _ => .ok cu
  | _ => .error (.missing "split compile unit")

def splitContext (image : Line.Image) (cu : Info.DebugUnit) (dir : Line.Path) : Line.Context :=
  { image.lineContext cu dir with split := true }

/-- A genuine boundary in .debug_line.dwo of this object. Here stmtList
is the macro header's offset, not a skeleton's DW_AT_stmt_list. -/
def SplitTable (image : Line.Image) (cu : Info.DebugUnit) (off : Nat) (ut : Line.UnitTable) : Prop :=
  ut.cu = cu ∧ ut.stmtList = off ∧
  Line.RootString image cu 3 ut.name ∧ Line.RootString image cu 0x1b ut.compDir ∧
  ut.table.header.directories[0]? = some ut.compDir ∧ ut.table.header.addressSize = cu.header.addressSize ∧
  ∃ data blocks b rest, image.sections .line = some data ∧
    Tables.Blocks image.endian (.ofBytes data) blocks ∧ b ∈ blocks ∧
    b.whole.pos = off ∧ b.format = cu.header.format ∧
    Line.Encodes (splitContext image cu ut.compDir) b.whole ut.table rest ∧ rest.remaining = 0

/-- A standalone DWO has no fallback to unsuffixed sections. -/
def splitTable (image : Line.Image) (cu : Info.DebugUnit) (off : Nat) :
    Except Line.LinkError Line.UnitTable := do
  let name ← Line.rootString image cu 3
  let dir ← Line.rootString image cu 0x1b
  let b ← (Tables.locate image.endian image.sections .start ⟨.line, off⟩
    cu.header.format).mapError .selection
  let (t, rest) ← (Line.decode (splitContext image cu dir) b.whole).mapError .line
  if t.header.directories[0]? = some dir ∧ t.header.addressSize = cu.header.addressSize ∧
      rest.remaining = 0 then .ok ⟨cu, name, dir, off, t⟩
  else .error (.mismatch "macro file table")

/-- Unique compiler read for a particular file number in the owning CU's
table. Includes the resolved path and the available content metadata. -/
def FileOrigin (ut : Line.UnitTable) (h : Line.History) (inv : Line.Invocation) (n id : Nat) : Prop :=
  ∃ src, (∀ j, h.assigned n j ↔ j = id) ∧ (∀ other, h.opened id other ↔ other = src) ∧
    Line.NamesInput ut.table inv.imageDir n src

def fileId (ut : Line.UnitTable) (obs : Line.Inputs) (n : Nat) : Option Nat :=
  if Line.checkFile ut.table obs n then obs.assigned n else none

def PrimaryInput (ut : Line.UnitTable) (h : Line.History) (inv : Line.Invocation) : Prop :=
  ∃ src, h.opened inv.primary src ∧
    h.assigned (ut.table.header.version.number 0) inv.primary ∧ Line.Primary ut inv src

end Silmaril.Dwarf.Macros
