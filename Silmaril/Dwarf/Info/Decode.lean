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

def stringBytes : Parser (List UInt8) := field Wire.zbytes

/-- Read declarations in order through a mandatory terminator. Pass the
preceding declarations to the item reader for duplicate detection. -/
def declarations {α : Type} (item : List α → Parser (Option α)) : Parser (List α) :=
  scan (fun out => do
    match ← item out with
    | none => return .inl out.reverse
    | some x => return .inr (x :: out)) []

/-- User-defined names can be framed by their standard forms. This
mode is confined to abbreviation reading and supplies no attribute class. -/
def specErrorWith (vendor : Bool) (p : Profile) (v : Version) (out : List Spec) (name form : Nat) : Option Error :=
  if name == 0 || form == 0 then some (.invalid "attribute terminator")
  else if out.any (·.name == name) then some (.invalid "duplicate attribute")
  else if vendor && 0x2000 ≤ name && name ≤ 0x3fff then
    if form == 0x16 || !(formClasses v form).isEmpty then none else some (.unsupported "form" form)
  else if (classes p v name).isEmpty then some (.unsupported "attribute" name)
  else if form == 0x16 then none
  else if (formClasses v form).isEmpty then some (.unsupported "form" form)
  else if (attributeClass p v name form).isNone then some (.invalid "attribute class")
  else none

def specError (p : Profile) (v : Version) (out : List Spec) (name form : Nat) : Option Error :=
  specErrorWith false p v out name form

/-- Zero is only legal as the paired (name, form) terminator. -/
def specWith (vendor : Bool) (p : Profile) (v : Version) (out : List Spec) : Parser (Option Spec) := do
  let name ← field Wire.uleb
  let form ← field Wire.uleb
  if name == 0 && form == 0 then return none
  if let some err := specErrorWith vendor p v out name form then throw err
  let ic ← if form == 0x21 then some <$> field Wire.sleb else pure none
  return some ⟨name, form, ic⟩

def spec (p : Profile) (v : Version) (out : List Spec) : Parser (Option Spec) :=
  specWith false p v out

def specs (p : Profile) (v : Version) : Parser (List Spec) :=
  declarations (spec p v)

def abbreviationWith (vendor : Bool) (p : Profile) (v : Version) (out : List Abbreviation) :
    Parser (Option Abbreviation) := do
  let code ← field Wire.uleb
  if code == 0 then return none
  if out.any (·.code == code) then throw (.invalid "duplicate abbreviation code")
  let tag ← field Wire.uleb
  if !knownTag v tag then throw (.unsupported "tag" tag)
  let children ← field (Wire.uint .little 1)
  if children > 1 then throw (.invalid "children flag")
  return some ⟨code, tag, children == 1, ← declarations (specWith vendor p v)⟩

def abbreviation (p : Profile) (v : Version) (out : List Abbreviation) : Parser (Option Abbreviation) :=
  abbreviationWith false p v out

def abbreviationsWith (vendor : Bool) (p : Profile) (v : Version) : Parser (List Abbreviation) :=
  declarations (abbreviationWith vendor p v)

def abbreviations (p : Profile) (v : Version) : Parser (List Abbreviation) :=
  declarations (abbreviation p v)

/-- V4 infers partial units from the root DIE after reading the common header. -/
def header (e : Wire.Endian) (fmt : Wire.Format) (id : UnitId) : Parser Header := do
  let v ← version
  let (k, size, abbr) ← common v
  let kind ← extra k
  let h : Header := ⟨id, v, fmt, size, abbr.value, kind, (← get).limit⟩
  unless h.allowed do throw (.invalid "unit section")
  return h
where
  version : Parser Version := do
    let ver ← field (Wire.uint e 2)
    match ver with
    | 4 => pure Version.v4
    | 5 => pure Version.v5
    | _ => throw (.unsupported "version" ver)
  common (v : Version) : Parser (Nat × Nat × Wire.Offset) := do
    let k ← if v == .v5 then field (Wire.uint e 1)
      else pure (if id.space == .types then 2 else 1)
    let sizeBefore ← if v == .v5 then field (Wire.uint e 1) else pure 0
    let abbr ← field (Wire.offset e fmt .abbrev)
    let size ← if v == .v4 then field (Wire.uint e 1) else pure sizeBefore
    if ![1, 2, 4, 8].contains size then throw (.unsupported "address size" size)
    return (k, size, abbr)
  extra (k : Nat) : Parser Kind := do
    match k with
    | 1 => pure Kind.compile
    | 2 | 6 => do
      let sig ← field (Wire.uint e 8)
      let displacement ← field (Wire.uint e fmt.offsetSize)
      pure (if k == 2 then .typeUnit sig displacement else .splitType sig displacement)
    | 3 => pure .partialUnit
    | 4 => Kind.skeleton <$> field (Wire.uint e 8)
    | 5 => Kind.splitCompile <$> field (Wire.uint e 8)
    | _ => throw (.unsupported "unit type" k)

/-- Repeated indirect selectors are allowed. Indirect implicit constants
consume a signed value from the DIE itself (DWARF 5 issue 221114.1). -/
def actualForm (form : Nat) : Parser Nat := fun c => go c.remaining form c
where
  go (fuel form : Nat) (c : Wire.Cursor) : Except Error (Nat × Wire.Cursor) :=
    if form = 0x16 then
      match fuel with
      | 0 => .error (.wire .truncated)
      | n + 1 =>
        match Wire.uleb c with
        | .error err => .error (.wire err)
        | .ok (f, mid) => go n f mid
    else .ok (form, c)

end Read

/-- Payload after the actual form has been selected. A block has a
fixed-width length or, for `none`, an unsigned LEB128 length. -/
inductive Layout where
  | fixed (width : Nat) | address (width : Nat)
  | unsignedLeb | signedLeb | string | block (lengthWidth : Option Nat)
  | empty (value : Value)
  deriving DecidableEq, Repr

/-- DWARF 4/5 §7.5. A direct implicit constant is supplied by the
abbreviation. An indirectly selected constant occupies a signed LEB128
field in the DIE. Version restrictions are imposed by `formClasses`. -/
def layout (h : Header) (form : Nat) (ic : Option Int) : Option Layout :=
  match form with
  | 0x01 => some (.address h.addressSize)
  | 0x03 => some (.block (some 2))
  | 0x04 => some (.block (some 4))
  | 0x05 | 0x12 | 0x26 | 0x2a => some (.fixed 2)
  | 0x06 | 0x13 | 0x1c | 0x28 | 0x2c => some (.fixed 4)
  | 0x07 | 0x14 | 0x20 | 0x24 => some (.fixed 8)
  | 0x08 => some .string
  | 0x09 | 0x18 => some (.block none)
  | 0x0a => some (.block (some 1))
  | 0x0b | 0x0c | 0x11 | 0x25 | 0x29 => some (.fixed 1)
  | 0x0d => some .signedLeb
  | 0x0e | 0x10 | 0x17 | 0x1d | 0x1f => some (.fixed h.format.offsetSize)
  | 0x0f | 0x15 | 0x1a | 0x1b | 0x22 | 0x23 => some .unsignedLeb
  | 0x19 => some (.empty (.unsigned 1))
  | 0x1e => some (.fixed 16)
  | 0x21 => some (match ic with | some n => .empty (.signed n) | none => .signedLeb)
  | 0x27 | 0x2b => some (.fixed 3)
  | _ => none

namespace Read

def blockLength (e : Wire.Endian) : Option Nat → Parser Nat
  | some w => field (Wire.uint e w)
  | none => field Wire.uleb

def payload (e : Wire.Endian) : Layout → Parser Value
  | .fixed w => Value.unsigned <$> field (Wire.uint e w)
  | .address w => Value.unsigned <$> field (Wire.address e w)
  | .unsignedLeb => Value.unsigned <$> field Wire.uleb
  | .signedLeb => Value.signed <$> field Wire.sleb
  | .string => Value.octets <$> stringBytes
  | .block w => do
    let n ← blockLength e w
    return .octets (← field (Wire.take n)).bytes
  | .empty v => pure v

def value (e : Wire.Endian) (h : Header) (form : Nat) (ic : Option Int) : Parser Value :=
  match layout h form ic with
  | some l => payload e l
  | none => throw (.unsupported "form" form)

/-- A caller-supplied specification must carry a constant exactly when
its declared form is implicit. Indirect specifications cannot supply one. -/
def readAttribute (e : Wire.Endian) (h : Header) (s : Spec) : Parser Attribute := do
  unless s.implicitValue.isSome == (s.form == 0x21) do
    throw (.invalid "implicit constant specification")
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
  let body ← scan (step e h table) (root.opens [], [])
  return ⟨h, root, body⟩
where
  step (e : Wire.Endian) (h : Header) (table : List Abbreviation)
      (st : List Nat × List Event) : Parser (List Event ⊕ (List Nat × List Event)) := do
    if (← get).remaining == 0 then return .inl st.2.reverse
    let ev ← event e h table st.1.head?
    let stack := match ev with
      | .entry d => d.opens st.1
      | .close .. => st.1.drop 1
    return .inr (stack, ev :: st.2)

def units (p : Profile) (e : Wire.Endian) (sections : Sections)
    (objectId : Nat) (space : Space) : Parser (List DebugUnit) :=
  scan step []
where
  step (out : List DebugUnit) : Parser (List DebugUnit ⊕ List DebugUnit) := do
    if (← get).remaining == 0 then return .inl out.reverse
    let start := (← get).pos
    let (fmt, body) ← field (Wire.contribution e)
    let (u, _) ← unit p e sections fmt ⟨objectId, space, start⟩ body
    return .inr (u :: out)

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
