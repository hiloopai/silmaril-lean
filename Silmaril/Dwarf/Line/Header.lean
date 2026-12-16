module

public import Silmaril.Dwarf.Line.Split

/-! # DWARF 4 and 5 §6.2.4 directory, file and machine headers -/

@[expose] public section

namespace Silmaril.Dwarf.Line

/-- Section contents must already be relocated. V4 takes its address size and
implicit directory zero from the CU. V5 carries both in the contribution. -/
structure Context where
  endian : Wire.Endian
  v4AddressSize : Nat
  v4CompDir : Path
  sections : Wire.Section → Option ByteArray
  /-- The selected supplementary object's .debug_str, never the primary .debug_sup. -/
  supplementaryStrings : Option ByteArray := none
  /-- All section keys then refer to one standalone DWO. Only v5 file tables are accepted. -/
  split : Bool := false

namespace Fields

open Grammar

def byte : Grammar Nat := uint .little 1

def unsigned : Grammar Nat := field Wire.uleb

def remaining : Grammar Nat := field fun c => .ok (c.remaining, c)

/-- Exact byte contents of a path field, stopping at the first NUL. -/
inductive PathField : Wire.Cursor → Path → Wire.Cursor → Prop where
  | endName {c rest} : Wire.Field .little 1 c 0 rest → PathField c [] rest
  | more {c mid b tail rest} :
      Wire.Field .little 1 c b mid → b ≠ 0 → PathField mid tail rest →
      PathField c (UInt8.ofNat b :: tail) rest

/-- NUL-terminated, bounded by the selected header, subrecord or string section. -/
def pathLoop : Nat → Path → Wire.Reader Path
  | 0, _, _ => .error .truncated
  | n + 1, acc, c => do
    let (b, rest) ← Wire.uint .little 1 c
    if b == 0 then return (acc.reverse, rest)
    pathLoop n (UInt8.ofNat b :: acc) rest

def path : Wire.Reader Path := fun c => pathLoop c.remaining [] c

/-- A reference into another section consumes no additional bytes of the header. -/
def referencedPath (ctx : Context) (fmt : Wire.Format) (target : Wire.Section) : Grammar Path := do
  let off ← field (Wire.offset ctx.endian fmt target)
  field fun c => do
    let start ← Wire.resolve ctx.sections off
    let (name, _) ← path start
    return (name, c)

def legacyFile (name : Path) : Grammar File := do
  let dir ← unsigned
  let time ← unsigned
  let size ← unsigned
  return { name, directory := dir, timestamp := some (.inl time), size := some size }

/-- A v4 list ends with an empty path, with no attributes after the terminator. -/
def terminated {α : Type} (item : Path → Grammar α) : Nat → Array α → Grammar (Array α)
  | 0, _ => reject (.malformed "unterminated table")
  | fuel + 1, acc => do
    let name ← field path
    if name.isEmpty then return acc
    let value ← item name
    terminated item fuel (acc.push value)

def counted {α : Type} (item : Grammar α) : Nat → Array α → Grammar (Array α)
  | 0, acc => value acc
  | n + 1, acc => do
    let x ← item
    counted item n (acc.push x)

def indexedForms : List Nat := [0x1a, 0x25, 0x26, 0x27, 0x28]

/-- DWARF 5 §6.2.4.2. Only these vendor forms have a known layout. -/
def vendorForms : List Nat :=
  [0x09, 0x0a, 0x03, 0x04, 0x0b, 0x05, 0x06, 0x07, 0x1e, 0x0c,
   0x1f, 0x0d, 0x17, 0x08, 0x0e, 0x0f] ++ indexedForms

def checkForm (split : Bool) (content form : Nat) : Grammar Unit := do
  if split && form ∈ [0x0e, 0x1d, 0x1f] then reject (.unsupported "direct split string" form)
  if !split && content == 1 && form ∈ indexedForms then reject (.unsupported "indexed path" form)
  let allowed ← match content with
    | 1 => pure ([0x08, 0x0e, 0x1d, 0x1f] ++ indexedForms)
    | 2 => pure [0x0b, 0x05, 0x0f]
    | 3 => pure [0x0f, 0x06, 0x07, 0x09]
    | 4 => pure [0x0f, 0x0b, 0x05, 0x06, 0x07]
    | 5 => pure [0x1e]
    | n => if 0x2000 ≤ n ∧ n ≤ 0x3fff then pure vendorForms else reject (.unsupported "content" n)
  if form ∉ allowed then reject (.unsupported "content/form pairing" form)

def description (split : Bool) : Grammar (Nat × Nat) := do
  let content ← unsigned
  let form ← unsigned
  checkForm split content form
  return (content, form)

def stringIndex (e : Wire.Endian) (form : Nat) : Grammar Nat :=
  if form = 0x1a then unsigned
  else if 0x25 ≤ form ∧ form ≤ 0x28 then uint e (form - 0x24)
  else reject (.unsupported "indexed form" form)

def number (e : Wire.Endian) : Nat → Grammar Nat
  | 0x0b => byte
  | 0x05 => uint e 2
  | 0x06 => uint e 4
  | 0x07 => uint e 8
  | 0x0f => unsigned
  | n => reject (.unsupported "numeric form" n)

/-- Consume vendor fields without interpreting their semantics or following
references. Retain the value and form for clients that understand the content. -/
def vendor (e : Wire.Endian) (fmt : Wire.Format) (form : Nat) : Grammar Datum := do
  match form with
  | 0x09 => return .octets (← slice (← unsigned)).bytes
  | 0x0a => return .octets (← slice (← byte)).bytes
  | 0x03 => return .octets (← slice (← uint e 2)).bytes
  | 0x04 => return .octets (← slice (← uint e 4)).bytes
  | 0x1e => return .octets (← slice 16).bytes
  | 0x08 => return .octets (← field path)
  | 0x0c => return .unsigned (← byte)
  | 0x0d => return .signed (← field Wire.sleb)
  | 0x17 | 0x1f | 0x0e => return .unsigned (← uint e fmt.offsetSize)
  | _ =>
    if form ∈ indexedForms then return .unsigned (← stringIndex e form)
    return .unsigned (← number e form)

def component (ctx : Context) (fmt : Wire.Format) (f : File)
    (desc : Nat × Nat) : Grammar File := do
  let (content, form) := desc
  match content with
  | 1 =>
    let name ← match form with
      | 0x08 => field path
      | 0x0e => referencedPath ctx fmt .str
      | 0x1d =>
        let sup := { ctx with sections := fun id => if id = .str then ctx.supplementaryStrings else none }
        referencedPath sup fmt .str
      | 0x1f => referencedPath ctx fmt .lineStr
      | _ => do
        let i ← stringIndex ctx.endian form
        match splitString ctx.endian ctx.sections fmt i with
        | .ok name => pure name
        | .error err => reject err
    return { f with name }
  | 2 => return { f with directory := ← number ctx.endian form }
  | 3 =>
    if form == 0x09 then
      let block ← slice (← unsigned)
      return { f with timestamp := some (.inr block.bytes) }
    return { f with timestamp := some (.inl (← number ctx.endian form)) }
  | 4 => return { f with size := some (← number ctx.endian form) }
  | 5 =>
    let digest ← slice 16
    return { f with md5 := some digest.bytes }
  | _ =>
    let datum ← vendor ctx.endian fmt form
    return { f with extensions := f.extensions.push ⟨content, form, datum⟩ }

/-- Check the schema before reading its entries, including a zero-count table. -/
def table (ctx : Context) (fmt : Wire.Format) : Grammar DescribedTable := do
  let fields ← counted (description ctx.split) (← byte) #[]
  let tags := fields.toList.map Prod.fst
  let n ← unsigned
  if !tags.Nodup || (n != 0 && 1 ∉ tags) then reject (.malformed "table schema")
  if n > (← remaining) then reject (.malformed "entry count")
  let item := fields.toList.foldlM (component ctx fmt) { name := [] }
  return ⟨fields, ← counted item n #[]⟩

def tables (ctx : Context) (fmt : Wire.Format) (h : Header) : Grammar Header := do
  match h.version with
  | .v4 =>
    let dirs ← terminated pure (← remaining) #[ctx.v4CompDir]
    let files ← terminated legacyFile (← remaining) #[]
    return { h with directories := dirs, files }
  | .v5 =>
    let dirs ← table ctx fmt
    let files ← table ctx fmt
    return { h with directories := dirs.entries.map File.name, directoryTable := some dirs,
                    files := files.entries, fileSchema := files.schema }

/-- Counts for standard opcodes 1–12. Opcode 9 has one fixed-width operand. -/
def lengths : List UInt8 := [0, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 1]

def parameters (ctx : Context) (fmt : Wire.Format) (v : Version) (size : Nat) :
    Grammar Header := do
  let minLength ← byte
  let maxOps ← byte
  let stmt ← byte
  let base ← byte
  let lineRange ← byte
  let opcodeBase ← byte
  let count := opcodeBase - 1
  let counts ← slice count
  if counts.bytes.take 12 != lengths.take count then reject (.malformed "standard opcode lengths")
  let lineBase := if base < 128 then Int.ofNat base else Int.ofNat base - 256
  let h ← tables ctx fmt {
    version := v, addressSize := size, minLength, maxOps, defaultStmt := stmt != 0,
    lineBase, lineRange, opcodeBase, directories := #[], files := #[] }
  if !h.valid then reject (.malformed "machine parameters")
  if !h.files.toList.all h.validFile then reject (.malformed "file table")
  return h

end Fields

/-- The declared header length bounds the tables, excluding the program. -/
def header (ctx : Context) (fmt : Wire.Format) : Grammar Header := do
  let version ← Grammar.uint ctx.endian 2
  let (v, size) ← match version with
    | 4 => pure (.v4, ctx.v4AddressSize)
    | 5 => do
      let size ← Fields.byte
      let seg ← Fields.byte
      if seg != 0 then Grammar.reject (.unsupported "segment selectors" seg)
      pure (.v5, size)
    | n => Grammar.reject (.unsupported "line version" n)
  if size ∉ [1, 2, 4, 8] then Grammar.reject (.unsupported "address size" size)
  let n ← Grammar.uint ctx.endian fmt.offsetSize
  let body ← Grammar.slice n
  if ctx.split then
    if version ≠ 5 then Grammar.reject (.unsupported "split line version" version)
    if (← Fields.remaining) ≠ 0 then Grammar.reject (.malformed "program in split file table")
  Grammar.inside body (Fields.parameters ctx fmt v size)

end Silmaril.Dwarf.Line
