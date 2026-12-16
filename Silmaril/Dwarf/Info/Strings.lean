module

public import Silmaril.Dwarf.Info.Links

/-! # DWARF 4/5 strings and contribution-bounded v5 string indices -/

@[expose] public section
namespace Silmaril.Dwarf.Info

/-- A complete offsets array, starting after the version and padding fields. -/
structure StringOffsets where
  format : Wire.Format
  entries : Wire.Cursor

/-- Walk from the beginning so a base cannot select a spurious header
embedded inside a previous contribution. DWARF 5 §§7.26 and 7.34. -/
def stringTables (e : Wire.Endian) (data : ByteArray) : Except Error (List StringOffsets) :=
  (parser (Wire.Cursor.ofBytes data)).map Prod.fst
where
  parser : Read.Parser (List StringOffsets) :=
    Read.scan (fun (out : List StringOffsets) => do
      if (← get).remaining == 0 then return .inl out.reverse
      let (fmt, body) ← Read.field (Wire.contribution e)
      let (ver, c) ← Read.field (Wire.uint e 2) body
      unless ver == 5 do throw (.unsupported "string offsets version" ver)
      let (pad, entries) ← Read.field (Wire.uint e 2) c
      unless pad == 0 && entries.remaining % fmt.offsetSize == 0 do
        throw (.invalid "string offsets layout")
      return .inr (⟨fmt, entries⟩ :: out)) []

def StringOffsets.read (t : StringOffsets) (e : Wire.Endian) (i : Nat) :
    Except Wire.Error Nat :=
  match Wire.take (i * t.format.offsetSize) t.entries with
  | .error err => .error err
  | .ok (_, c) => (Wire.uint e t.format.offsetSize c).map Prod.fst

/-- A complete, in-bounds offset entry with its exact radix digits. -/
def StringOffsets.Entry (t : StringOffsets) (e : Wire.Endian) (i off : Nat) : Prop :=
  ∃ s : Wire.Cursor, s.data = t.entries.data ∧
    s.pos = t.entries.pos + i * t.format.offsetSize ∧
    s.limit = s.pos + t.format.offsetSize ∧ s.limit ≤ t.entries.limit ∧
    off < 256 ^ t.format.offsetSize ∧ s.bytes = Wire.encode e t.format.offsetSize off

/-- For a standalone DWO with no explicit base, demand a single table.
No string base is inherited from the skeleton (erratum 221203.1). -/
def stringTable (e : Wire.Endian) (sections : Sections) (u : DebugUnit) :
    Except Error StringOffsets := do
  let some data := sections .strOffsets | throw (.wire .missingSection)
  let tables ← stringTables e data
  let t ← match u.root.attribute 0x72 with
    | some ⟨_, 0x17, .unsigned base⟩ =>
      select "string offsets base" tables (·.entries.pos == base)
    | some _ => throw (.invalid "string offsets base")
    | none =>
      if u.header.id.space == .dwo then select "split string table" tables (fun _ => true)
      else throw (.missing "string offsets base")
  unless t.format == u.header.format do throw (.invalid "string offsets format")
  return t

/-- Validate the exact source slice including its terminator. Embedded NULs
are excluded, but an empty string and a suffix of a longer string are legal. -/
def CStringAt (data : ByteArray) (pos : Nat) (bs : List UInt8) : Prop :=
  pos + bs.length < data.size ∧ 0 ∉ bs ∧
    (data.extract pos (pos + bs.length + 1)).data.toList = bs ++ [0]

instance (data pos bs) : Decidable (CStringAt data pos bs) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def stringAt (sections : Sections) (off : Wire.Offset) : Except Error (List UInt8) :=
  match Wire.resolve sections off with
  | .error err => .error (.wire err)
  | .ok c =>
    match Read.stringBytes c with
    | .error err => .error err
    | .ok (bs, _) =>
      if CStringAt c.data off.value bs then .ok bs else .error (.invalid "string slice")

/-- A collection of objects whose section and unit identities were assigned
consistently by the caller. -/
structure Context where
  catalog : Catalog
  sections : Nat → Sections
  endian : Wire.Endian

/-- The destination of a string-valued form. -/
inductive StringSource where
  | literal (bs : List UInt8)
  | localOffset (off : Wire.Offset)
  | supplementary (pos : Nat)
  | indexed (i : Nat)
  deriving DecidableEq, Repr

def Attribute.stringSource? (a : Attribute) : Option StringSource :=
  match a.form, a.value with
  | 0x08, .octets bs => some (.literal bs)
  | 0x0e, .unsigned n => some (.localOffset ⟨.str, n⟩)
  | 0x1f, .unsigned n => some (.localOffset ⟨.lineStr, n⟩)
  | 0x1d, .unsigned n => some (.supplementary n)
  | 0x1a, .unsigned i | 0x25, .unsigned i | 0x26, .unsigned i
  | 0x27, .unsigned i | 0x28, .unsigned i => some (.indexed i)
  | _, _ => none

def StoredString (sections : Sections) (off : Wire.Offset) (bs : List UInt8) : Prop :=
  ∃ data, sections off.sectionId = some data ∧ CStringAt data off.value bs

/-- The byte contract for the destination of an attribute. For indexed
strings, table selection is an explicit premise and the entry is specified
by its slice and radix digits. -/
def StringValue (ctx : Context) (u : DebugUnit) (a : Attribute) (bs : List UInt8) : Prop :=
  let obj := u.header.id.objectId
  match a.stringSource? with
  | none => False
  | some (.literal xs) => xs = bs
  | some (.localOffset off) => StoredString (ctx.sections obj) off bs
  | some (.supplementary n) =>
    ∃ sup, ctx.catalog.Paired obj sup ∧ StoredString (ctx.sections sup) ⟨.str, n⟩ bs
  | some (.indexed i) =>
    ∃ t n, stringTable ctx.endian (ctx.sections obj) u = .ok t ∧
      t.Entry ctx.endian i n ∧ StoredString (ctx.sections obj) ⟨.str, n⟩ bs

/-- Resolve all standard string forms to raw bytes. Character-set and UTF-8
validation are separate from reference resolution. -/
def Context.string (ctx : Context) (u : DebugUnit) (a : Attribute) :
    Except Error (List UInt8) := do
  let obj := u.header.id.objectId
  let sections := ctx.sections obj
  match a.stringSource? with
  | none => throw (.invalid "string form")
  | some (.literal bs) => return bs
  | some (.localOffset off) => stringAt sections off
  | some (.supplementary n) =>
    let sup ← ctx.catalog.supplementFor obj
    stringAt (ctx.sections sup) ⟨.str, n⟩
  | some (.indexed i) =>
    let t ← stringTable ctx.endian sections u
    let n ← (t.read ctx.endian i).mapError Error.wire
    stringAt sections ⟨.str, n⟩

/-- Every string attribute, including those outside the subprograms of interest. -/
def Context.checkStrings (ctx : Context) : Except Error Unit :=
  ctx.catalog.units.forM fun u => u.entries.forM fun d => d.attrs.forM fun a => do
    if (formClasses u.header.version a.form).contains .string then
      let _ ← ctx.string u a

end Silmaril.Dwarf.Info
