module

public import Silmaril.Dwarf.Macros.Encoding
public import Silmaril.Dwarf.Macros.Files

/-! # Macro contributions of one CU and its optional supplementary object -/

@[expose] public section
namespace Silmaril.Dwarf.Macros

inductive Error where
  | bytes (issue : Wire.Issue)
  | info (issue : Info.Error)
  | line (issue : Line.LinkError)
  | missing (what : String)
  | invalid (what : String)
  | unsupported (feature : String)
  | budget
  deriving DecidableEq, Repr

def requireSome {α : Type} (what : String) : Option α → Except Error α
  | some v => .ok v
  | none => .error (.missing what)

def Profile.sectionId : Profile → Wire.Section
  | .macinfo _ => .macinfo
  | .dwarf5 => .macroInfo

def Profile.attribute : Profile → Nat
  | .macinfo _ => 0x43
  | .dwarf5 => 0x79

def profileFor (ut : Line.UnitTable) : Profile :=
  if ut.cu.header.version = .v4 then .macinfo ut.stmtList else .dwarf5

structure Selection where
  root : Records
  units : List Records

/-- Actual attribute, complete section grammar and a unique unit boundary. -/
def Selected (image : Line.Image) (cu : Info.DebugUnit) (p : Profile) (s : Selection) : Prop :=
  cu.root.attribute p.attribute = some ⟨p.attribute, 0x17, .unsigned s.root.start⟩ ∧
  (∃ data, image.sections p.sectionId = some data ∧ Encodes image.endian p data s.units) ∧
  s.units.filter (·.start == s.root.start) = [s.root]

def macroOffset (cu : Info.DebugUnit) (p : Profile) : Except Error Nat :=
  match cu.root.attribute p.attribute with
  | some ⟨code, 0x17, .unsigned n⟩ =>
    if code = p.attribute then .ok n else .error (.invalid "macro attribute")
  | none => .error (.missing "macro pointer")
  | _ => .error (.unsupported "macro pointer form")

def selectRoot (image : Line.Image) (cu : Info.DebugUnit) (p : Profile) : Except Error Selection := do
  let off ← macroOffset cu p
  let data ← requireSome "macro section" (image.sections p.sectionId)
  let us ← (scanSection image.endian p data).mapError .bytes
  let u ← (Info.select "macro unit start" us (·.start == off)).mapError .info
  return ⟨u, us⟩

structure Home where
  image : Line.Image
  source : Line.UnitTable
  macros : Selection

/-- Ordinary CU linkage or a split CU with its own macro-referenced file table. -/
def Linked (image : Line.Image) (start : Nat) (split : Bool) (home : Home) : Prop :=
  home.image = image ∧
    if split then
      OwnsSplit image start home.source.cu ∧ Selected image home.source.cu .dwarf5 home.macros ∧
      ∃ off, home.macros.root.header.lineTable = some off ∧
        SplitTable image home.source.cu off home.source
    else
      Line.Linked image start home.source ∧
      Selected image home.source.cu (profileFor home.source) home.macros

/-- Pass either ordinary sections or the suffixed sections of one standalone
DWO. In the latter case the root macro header selects the split line table. -/
def load (image : Line.Image) (start : Nat) (split : Bool) : Except Error Home :=
  if split then do
    let cu ← (splitCU image start).mapError .info
    let s ← selectRoot image cu .dwarf5
    let off ← requireSome "split line offset" s.root.header.lineTable
    let source ← (splitTable image cu off).mapError .line
    return ⟨image, source, s⟩
  else do
    let ut ← (Line.openUnit image start).mapError .line
    let s ← selectRoot image ut.cu (profileFor ut)
    return ⟨image, ut, s⟩

structure Peer where
  image : Line.Image
  units : List Records

/-- The descriptor bytes must come from the respective .debug_sup sections. -/
def Descriptor (obj : Line.Image) (s : Info.Supplement) : Prop :=
  ∃ data, obj.sections .sup = some data ∧ Info.decodeSupplement obj.endian obj.objectId data = .ok s

def descriptor (obj : Line.Image) : Except Error Info.Supplement := do
  let data ← requireSome ".debug_sup" (obj.sections .sup)
  (Info.decodeSupplement obj.endian obj.objectId data).mapError .info

def Paired (image : Line.Image) (peer : Peer) : Prop :=
  (∃ a b, Descriptor image a ∧ Descriptor peer.image b ∧
    (Info.Catalog.mk [] [a,b]).Paired image.objectId peer.image.objectId) ∧
  match peer.image.sections .macroInfo with
  | none => peer.units = []
  | some data => Encodes peer.image.endian .dwarf5 data peer.units

/-- Check two descriptors for complementary roles and a common nonempty
identifier. A strings-only supplementary file need not have macro units. -/
def pair (image other : Line.Image) : Except Error Peer := do
  let a ← descriptor image
  let b ← descriptor other
  let id ← ((Info.Catalog.mk [] [a,b]).supplementFor image.objectId).mapError .info
  if id = other.objectId then
    match other.sections .macroInfo with
    | none => .ok ⟨other, []⟩
    | some data =>
      let us ← (scanSection other.endian .dwarf5 data).mapError .bytes
      return ⟨other, us⟩
  else .error (.invalid "supplement identity")

end Silmaril.Dwarf.Macros
