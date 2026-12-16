module

public import Silmaril.Dwarf.Info.Header

/-! # Checked unit decoder for relocated DWARF section bytes -/

@[expose] public section
namespace Silmaril.Dwarf.Info

inductive Error where
  | wire (cause : Wire.Error)
  | unsupported (field : String) (code : Nat)
  | invalid (reason : String)
  | missing (what : String)
  | ambiguous (what : String)
  | mismatch (what : String)
  deriving DecidableEq, Repr

/-- Caller-selected logical sections of a single object, after relocation.
For a DWO, supply the corresponding suffixed sections under the same keys. -/
abbrev Sections := Wire.Section → Option ByteArray

structure Spec where
  name : Nat
  form : Nat
  implicitValue : Option Int
  deriving DecidableEq, Repr

structure Abbreviation where
  code : Nat
  tag : Nat
  children : Bool
  specs : List Spec
  deriving DecidableEq, Repr

namespace Read

abbrev Parser := StateT Wire.Cursor (Except Error)

def field {α : Type} (r : Wire.Reader α) : Parser α := fun c =>
  (r c).mapError Error.wire

/-- Each continuing step consumes at least one byte. The extra step can
detect the end of the slice. Structural recursion permits kernel reduction. -/
def scan {σ α : Type} (step : σ → Parser (Sum α σ)) (init : σ) : Parser α := do
  go ((← get).remaining + 1) init
where
  go : Nat → σ → Parser α
    | 0, _ => throw (.wire .truncated)
    | n + 1, st => do
      match ← step st with
      | .inl result => pure result
      | .inr next => go n next

def stringBytes : Parser (List UInt8) :=
  scan (fun (bs : List UInt8) => do
    let b ← field (Wire.uint .little 1)
    if b == 0 then return .inl bs.reverse
    return .inr (UInt8.ofNat b :: bs)) []

/-- Zero is only legal as the paired (name, form) terminator. -/
def specs (p : Profile) (v : Version) : Parser (List Spec) :=
  scan (fun (out : List Spec) => do
    let name ← field Wire.uleb
    let form ← field Wire.uleb
    if name == 0 && form == 0 then return .inl out.reverse
    if name == 0 || form == 0 then throw (.invalid "attribute terminator")
    if out.any (·.name == name) then throw (.invalid "duplicate attribute")
    if (classes p v name).isEmpty then throw (.unsupported "attribute" name)
    if form != 0x16 then
      if (formClasses v form).isEmpty then throw (.unsupported "form" form)
      if (attributeClass p v name form).isNone then throw (.invalid "attribute class")
    let ic ← if form == 0x21 then some <$> field Wire.sleb else pure none
    return .inr (⟨name, form, ic⟩ :: out)) []

def abbreviations (p : Profile) (v : Version) : Parser (List Abbreviation) :=
  scan (fun (out : List Abbreviation) => do
    let code ← field Wire.uleb
    if code == 0 then return .inl out.reverse
    if out.any (·.code == code) then throw (.invalid "duplicate abbreviation code")
    let tag ← field Wire.uleb
    if !knownTag v tag then throw (.unsupported "tag" tag)
    let children ← field (Wire.uint .little 1)
    if children > 1 then throw (.invalid "children flag")
    return .inr (⟨code, tag, children == 1, ← specs p v⟩ :: out)) []

/-- V4 infers partial units from the root DIE after reading the common header. -/
def header (e : Wire.Endian) (fmt : Wire.Format) (id : UnitId) : Parser Header := do
  let ver ← field (Wire.uint e 2)
  let v ← match ver with
    | 4 => pure Version.v4
    | 5 => pure Version.v5
    | _ => throw (.unsupported "version" ver)
  let k ← if v == .v5 then field (Wire.uint e 1)
    else pure (if id.space == .types then 2 else 1)
  let sizeBefore ← if v == .v5 then field (Wire.uint e 1) else pure 0
  let abbr ← field (Wire.offset e fmt .abbrev)
  let size ← if v == .v4 then field (Wire.uint e 1) else pure sizeBefore
  if ![1, 2, 4, 8].contains size then throw (.unsupported "address size" size)
  let kind ← match k with
    | 1 => pure Kind.compile
    | 2 | 6 => do
      let sig ← field (Wire.uint e 8)
      let displacement ← field (Wire.uint e fmt.offsetSize)
      pure (if k == 2 then .typeUnit sig displacement else .splitType sig displacement)
    | 3 => pure .partialUnit
    | 4 => Kind.skeleton <$> field (Wire.uint e 8)
    | 5 => Kind.splitCompile <$> field (Wire.uint e 8)
    | _ => throw (.unsupported "unit type" k)
  let h : Header := ⟨id, v, fmt, size, abbr.value, kind, (← get).limit⟩
  unless h.allowed do throw (.invalid "unit section")
  return h

/-- Repeated indirect selectors are allowed. Indirect implicit constants
consume a signed value from the DIE itself (DWARF 5 issue 221114.1). -/
def actualForm (form : Nat) : Parser Nat := do
  if form != 0x16 then return form
  scan (fun _ => do
    let f ← field Wire.uleb
    return if f == 0x16 then .inr () else .inl f) ()

def value (e : Wire.Endian) (h : Header) (form : Nat) (ic : Option Int) : Parser Value := do
  let fixed := fun n => Value.unsigned <$> field (Wire.uint e n)
  let block := fun n => Value.octets <$> (Wire.Cursor.bytes <$> field (Wire.take n))
  match form with
  | 0x01 => Value.unsigned <$> field (Wire.address e h.addressSize)
  | 0x03 => block (← field (Wire.uint e 2))
  | 0x04 => block (← field (Wire.uint e 4))
  | 0x05 | 0x12 | 0x26 | 0x2a => fixed 2
  | 0x06 | 0x13 | 0x1c | 0x28 | 0x2c => fixed 4
  | 0x07 | 0x14 | 0x20 | 0x24 => fixed 8
  | 0x08 => Value.octets <$> stringBytes
  | 0x09 | 0x18 => block (← field Wire.uleb)
  | 0x0a => block (← field (Wire.uint e 1))
  | 0x0b | 0x0c | 0x11 | 0x25 | 0x29 => fixed 1
  | 0x0d => Value.signed <$> field Wire.sleb
  | 0x0e | 0x10 | 0x17 | 0x1d | 0x1f => fixed h.format.offsetSize
  | 0x0f | 0x15 | 0x1a | 0x1b | 0x22 | 0x23 => Value.unsigned <$> field Wire.uleb
  | 0x19 => pure (.unsigned 1)
  | 0x1e => fixed 16
  | 0x21 =>
    match ic with
    | some n => pure (.signed n)
    | none => Value.signed <$> field Wire.sleb
  | 0x27 | 0x2b => fixed 3
  | _ => throw (.unsupported "form" form)

def readAttribute (e : Wire.Endian) (h : Header) (s : Spec) : Parser Attribute := do
  let f ← actualForm s.form
  if (formClasses h.version f).isEmpty then throw (.unsupported "form" f)
  return ⟨s.name, f, ← value e h f s.implicitValue⟩

def event (e : Wire.Endian) (h : Header) (table : List Abbreviation)
    (parent : Option Nat) : Parser Event := do
  let start := (← get).pos
  let code ← field Wire.uleb
  if code == 0 then return .close start (← get).pos
  let some a := table.find? (·.code == code) | throw (.missing "abbreviation")
  let attrs ← a.specs.mapM (readAttribute e h)
  return .entry ⟨start, (← get).pos, parent, code, a.tag, a.children, attrs⟩

def unit (p : Profile) (e : Wire.Endian) (sections : Sections) (fmt : Wire.Format)
    (id : UnitId) : Parser DebugUnit := do
  let h ← header e fmt id
  let c ← (Wire.resolve sections ⟨.abbrev, h.abbrevOffset⟩).mapError Error.wire
  let (table, _) ← abbreviations p h.version c
  let .entry root ← event e h table none | throw (.invalid "null root")
  let h := if h.version == .v4 && h.kind == .compile && root.tag == 0x3c then
      { h with kind := .partialUnit } else h
  let body ← scan (fun (st : List Nat × List Event) => do
    if (← get).remaining == 0 then return .inl st.2.reverse
    let ev ← event e h table st.1.head?
    let stack := match ev with
      | .entry d => d.opens st.1
      | .close .. => st.1.drop 1
    return .inr (stack, ev :: st.2)) (root.opens [], [])
  return ⟨h, root, body⟩

def units (p : Profile) (e : Wire.Endian) (sections : Sections)
    (objectId : Nat) (space : Space) : Parser (List DebugUnit) :=
  scan (fun (out : List DebugUnit) => do
    if (← get).remaining == 0 then return .inl out.reverse
    let start := (← get).pos
    let (fmt, body) ← field (Wire.contribution e)
    let (u, _) ← unit p e sections fmt ⟨objectId, space, start⟩ body
    return .inr (u :: out)) []

end Read

def Space.sectionId : Space → Wire.Section
  | .info | .dwo => .info
  | .types => .types

/-- Every unit is structurally well formed, in the selected section, and the
contributions tile the full half-open interval without gaps. -/
def Covers (p : Profile) (objectId : Nat) (space : Space) (limit : Nat) :
    Nat → List DebugUnit → Prop
  | pos, [] => pos = limit
  | pos, u :: us => u.header.id = ⟨objectId, space, pos⟩ ∧ u.WellFormed p ∧
    Covers p objectId space limit u.header.stop us

def checkSection (p : Profile) (objectId : Nat) (space : Space) (limit : Nat) :
    Nat → List DebugUnit → Bool
  | pos, [] => pos == limit
  | pos, u :: us => u.header.id == ⟨objectId, space, pos⟩ && u.check p &&
    checkSection p objectId space limit u.header.stop us

/-- Decode one entire relocated section. Missing and present-but-empty differ.
Reference targets, indexed values and source truth require separate evidence. -/
def decode (p : Profile) (e : Wire.Endian) (sections : Sections)
    (objectId : Nat) (space : Space) : Except Error (List DebugUnit) :=
  match sections space.sectionId with
  | none => .error (.wire .missingSection)
  | some bytes =>
    match Read.units p e sections objectId space (Wire.Cursor.ofBytes bytes) with
    | .error err => .error err
    | .ok (us, _) =>
      if checkSection p objectId space bytes.size 0 us &&
          us.all (fun u => decide (u.header.Encoded e bytes)) then .ok us
      else .error (.invalid "unit tree or attribute")

end Silmaril.Dwarf.Info
