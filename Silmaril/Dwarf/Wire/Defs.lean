module

/-!
# DWARF wire format

Object-independent readers for DWARF 4 and 5 §§7.2, 7.4, 7.6.
See [the Wire guide](../../../docs/ssa/dwarf/wire.md) for the accepted profile.
-/

@[expose] public section
namespace Silmaril.Dwarf.Wire

inductive Endian where
  | little | big
  deriving DecidableEq, Repr, Inhabited

inductive Format where
  | dwarf32 | dwarf64
  deriving DecidableEq, Repr, Inhabited

/-- Width of a format-dependent section offset, independent of address size. -/
def Format.offsetSize : Format → Nat
  | .dwarf32 => 4
  | .dwarf64 => 8

def Format.lengthSize : Format → Nat
  | .dwarf32 => 4
  | .dwarf64 => 12

/-- Logical section kinds. Object identity and split/package selection are external. -/
inductive Section where
  | info | abbrev | line | str | lineStr | addr | strOffsets
  | ranges | rnglists | loc | loclists | frame | aranges
  | types | pubnames | pubtypes | macinfo | macroInfo | names | sup | cuIndex | tuIndex
  deriving DecidableEq, Repr, Inhabited

/-- Ordinary ELF spelling. Split and compressed aliases require object-level handling. -/
def Section.name : Section → String
  | .info => ".debug_info"
  | .abbrev => ".debug_abbrev"
  | .line => ".debug_line"
  | .str => ".debug_str"
  | .lineStr => ".debug_line_str"
  | .addr => ".debug_addr"
  | .strOffsets => ".debug_str_offsets"
  | .ranges => ".debug_ranges"
  | .rnglists => ".debug_rnglists"
  | .loc => ".debug_loc"
  | .loclists => ".debug_loclists"
  | .frame => ".debug_frame"
  | .aranges => ".debug_aranges"
  | .types => ".debug_types"
  | .pubnames => ".debug_pubnames"
  | .pubtypes => ".debug_pubtypes"
  | .macinfo => ".debug_macinfo"
  | .macroInfo => ".debug_macro"
  | .names => ".debug_names"
  | .sup => ".debug_sup"
  | .cuIndex => ".debug_cu_index"
  | .tuIndex => ".debug_tu_index"

def Section.all : List Section :=
  [.info, .abbrev, .line, .str, .lineStr, .addr, .strOffsets, .ranges, .rnglists,
    .loc, .loclists, .frame, .aranges, .types, .pubnames, .pubtypes, .macinfo,
    .macroInfo, .names, .sup, .cuIndex, .tuIndex]

def Section.ofName? (s : String) : Option Section :=
  Section.all.find? fun k => k.name == s

structure Offset where
  sectionId : Section
  value : Nat
  deriving DecidableEq, Repr, Inhabited

inductive Error where
  | truncated | reservedLength | lebOverflow | unsupportedWidth
  | missingSection | badOffset
  deriving DecidableEq, Repr, Inhabited

/-- Half-open section slice. Positions stay relative to the original bytes. -/
structure Cursor where
  data : ByteArray
  pos : Nat
  limit : Nat
  bounded : pos ≤ limit ∧ limit ≤ data.size

def Cursor.ofBytes (data : ByteArray) : Cursor :=
  ⟨data, 0, data.size, Nat.zero_le _, Nat.le_refl _⟩

def Cursor.remaining (c : Cursor) : Nat := c.limit - c.pos

/-- Resolve a reference to a byte in a selected object. One-past-end is not a target. -/
def resolve (sections : Section → Option ByteArray) (off : Offset) : Except Error Cursor :=
  match sections off.sectionId with
  | none => .error .missingSection
  | some bs =>
    if h : off.value < bs.size then .ok ⟨bs, off.value, bs.size, Nat.le_of_lt h, Nat.le_refl _⟩
    else .error .badOffset

/-- On failure no advanced cursor is returned. -/
abbrev Reader (α : Type) := Cursor → Except Error (α × Cursor)

/-- Split off exactly n bytes, sharing the underlying array. -/
def take (n : Nat) : Reader Cursor := fun c =>
  if h : c.pos + n ≤ c.limit then
    .ok (⟨c.data, c.pos, c.pos + n, Nat.le_add_right _ _, Nat.le_trans h c.bounded.2⟩,
         ⟨c.data, c.pos + n, c.limit, h, c.bounded.2⟩)
  else .error .truncated

/-- Materialize only the selected slice, in wire order. -/
def Cursor.bytes (c : Cursor) : List UInt8 :=
  List.ofFn fun i : Fin c.remaining =>
    c.data[c.pos + i.val]'(by have := c.bounded; have := i.isLt; unfold remaining at *; omega)

/-- Reverse for big endian so that the first digit has weight one. -/
def Endian.order (e : Endian) (bs : List UInt8) : List UInt8 :=
  match e with
  | .little => bs
  | .big => bs.reverse

def decode (e : Endian) (bs : List UInt8) : Nat :=
  (e.order bs).foldr (fun b acc => b.toNat + 256 * acc) 0

/-- Raw n-byte unsigned field. Width zero denotes the empty field. -/
def uint (e : Endian) (n : Nat) : Reader Nat := fun c =>
  match take n c with
  | .error err => .error err
  | .ok (s, rest) => .ok (decode e s.bytes, rest)

def offset (e : Endian) (f : Format) (target : Section) : Reader Offset := fun c =>
  match uint e f.offsetSize c with
  | .error err => .error err
  | .ok (n, rest) => .ok (⟨target, n⟩, rest)

/-- Flat address profile. Reject other sizes without consuming input. -/
def address (e : Endian) (size : Nat) : Reader Nat := fun c =>
  if size ∈ [1, 2, 4, 8] then uint e size c else .error .unsupportedWidth

/-- Read the length field only. The length excludes the field itself. -/
def initialLength (e : Endian) : Reader (Format × Nat) := fun c =>
  match uint e 4 c with
  | .error err => .error err
  | .ok (n, rest) =>
    if n < 0xfffffff0 then .ok ((.dwarf32, n), rest)
    else if n = 0xffffffff then
      match uint e 8 rest with
      | .error err => .error err
      | .ok (m, tail) => .ok ((.dwarf64, m), tail)
    else .error .reservedLength

/-- Bound the payload by the declared length before decoding any of its fields. -/
def contribution (e : Endian) : Reader (Format × Cursor) := fun c =>
  match initialLength e c with
  | .error err => .error err
  | .ok ((fmt, n), start) =>
    match take n start with
    | .error err => .error err
    | .ok (body, rest) => .ok ((fmt, body), rest)

/-- Nonempty sequence of seven-bit digits, least significant first. -/
inductive Leb where
  | last (d : Fin 128)
  | more (d : Fin 128) (higher : Leb)
  deriving DecidableEq, Repr

def Leb.unsigned : Leb → Nat
  | .last d => d.val
  | .more d ds => d.val + 128 * ds.unsigned

def Leb.signed : Leb → Int
  | .last d => if d.val < 64 then d.val else (d.val : Int) - 128
  | .more d ds => d.val + 128 * ds.signed

/-- Stop at the first clear continuation bit. Fuel is a byte limit. -/
def readLeb : Nat → Reader Leb
  | 0, _ => .error .lebOverflow
  | k + 1, c =>
    if h : c.pos < c.limit then
      let b := (c.data[c.pos]'(Nat.lt_of_lt_of_le h c.bounded.2)).toNat
      let next : Cursor := ⟨c.data, c.pos + 1, c.limit, h, c.bounded.2⟩
      if lo : b < 128 then .ok (.last ⟨b, lo⟩, next)
      else
        match readLeb k next with
        | .error err => .error err
        | .ok (ds, rest) => .ok (.more ⟨b % 128, by omega⟩ ds, rest)
    else .error .truncated

/-- 64-bit unsigned profile. Redundant zero extension is allowed within ten bytes. -/
def uleb : Reader Nat := fun c =>
  match readLeb 10 c with
  | .error err => .error err
  | .ok (ds, rest) =>
    if ds.unsigned < 2 ^ 64 then .ok (ds.unsigned, rest) else .error .lebOverflow

/-- 64-bit signed profile. Redundant sign extension is allowed within ten bytes. -/
def sleb : Reader Int := fun c =>
  match readLeb 10 c with
  | .error err => .error err
  | .ok (ds, rest) =>
    if -(2 ^ 63) ≤ ds.signed ∧ ds.signed < 2 ^ 63 then .ok (ds.signed, rest)
    else .error .lebOverflow

/-- The low n digits of v in radix 256. -/
def lowBytes : Nat → Nat → List UInt8
  | 0, _ => []
  | n + 1, v => UInt8.ofNat v :: lowBytes n (v / 256)

/-- Exact encoding when v fits, truncation modulo 256^n otherwise. -/
def encode (e : Endian) (n v : Nat) : List UInt8 :=
  e.order (lowBytes n v)

/-- The new reader still refers to the same section and end boundary. -/
def Advanced (c rest : Cursor) (n : Nat) : Prop :=
  rest.data = c.data ∧ rest.limit = c.limit ∧ rest.pos = c.pos + n

/-- Independent split contract in original section coordinates. -/
def Partition (c s rest : Cursor) (n : Nat) : Prop :=
  s.data = c.data ∧ s.pos = c.pos ∧ s.limit = c.pos + n ∧ Advanced c rest n

/-- Characterize an integer field by its radix digits and exact span. -/
def Field (e : Endian) (n : Nat) (c : Cursor) (v : Nat) (rest : Cursor) : Prop :=
  ∃ s, Partition c s rest n ∧ v < 256 ^ n ∧ s.bytes = encode e n v

/-- Independent grammar of the format discriminator and length fields. -/
def LengthFields (e : Endian) (f : Format) (c : Cursor) (n : Nat) (rest : Cursor) : Prop :=
  match f with
  | .dwarf32 => n < 0xfffffff0 ∧ Field e 4 c n rest
  | .dwarf64 => ∃ mid, Field e 4 c 0xffffffff mid ∧ Field e 8 mid n rest

def Leb.size : Leb → Nat
  | .last _ => 1
  | .more _ ds => ds.size + 1

/-- Independent wire spelling. The final byte has a clear high bit. -/
def Leb.bytes : Leb → List UInt8
  | .last d => [UInt8.ofNat d.val]
  | .more d ds => UInt8.ofNat (128 + d.val) :: ds.bytes

/-- The bytes occur in order starting at the given section offset. -/
def AtBytes (data : ByteArray) (pos : Nat) : List UInt8 → Prop
  | [] => True
  | b :: bs => data.data[pos]? = some b ∧ AtBytes data (pos + 1) bs

def LebField (k : Nat) (c : Cursor) (ds : Leb) (rest : Cursor) : Prop :=
  ds.size ≤ k ∧ AtBytes c.data c.pos ds.bytes ∧ Advanced c rest ds.size

/-- Emit at most k+1 digits. The final digit truncates if the value does not fit. -/
def unsignedDigits : Nat → Nat → Leb
  | 0, v => .last ⟨v % 128, by omega⟩
  | k + 1, v =>
    if h : v < 128 then .last ⟨v, h⟩
    else .more ⟨v % 128, by omega⟩ (unsignedDigits k (v / 128))

/-- Signed encoding uses Euclidean division so negative values sign-extend. -/
def signedDigits (k : Nat) (v : Int) : Leb :=
  let d : Fin 128 := ⟨(v % 128).toNat, by omega⟩
  match k with
  | 0 => .last d
  | k + 1 =>
    if -64 ≤ v ∧ v < 64 then .last d
    else .more d (signedDigits k (v / 128))

/-- Sign bit of the terminating digit. -/
def Leb.negative : Leb → Bool
  | .last d => decide (64 ≤ d.val)
  | .more _ ds => ds.negative

/-- Encode the length discriminator and fields. See length_roundtrip for valid lengths. -/
def lengthBytes (e : Endian) (f : Format) (n : Nat) : List UInt8 :=
  match f with
  | .dwarf32 => encode e 4 n
  | .dwarf64 => encode e 4 0xffffffff ++ encode e 8 n

def Format.lengthBound : Format → Nat
  | .dwarf32 => 0xfffffff0
  | .dwarf64 => 2 ^ 64

/-- Scan to the first zero byte. The digit and string readers operate on raw bytes. -/
def zbytesAux : Nat → List UInt8 → Reader (List UInt8)
  | 0, _, _ => .error .truncated
  | k + 1, acc, c =>
    if h : c.pos < c.limit then
      let b := c.data[c.pos]'(Nat.lt_of_lt_of_le h c.bounded.2)
      let next : Cursor := ⟨c.data, c.pos + 1, c.limit, h, c.bounded.2⟩
      if b = 0 then .ok (acc.reverse, next) else zbytesAux k (b :: acc) next
    else .error .truncated

/-- Exclude the terminating zero from the result. No character encoding is assumed. -/
def zbytes : Reader (List UInt8) := fun c => zbytesAux c.remaining [] c

/-- Keep unsupported constructs distinct from malformed input and field errors. -/
inductive Issue where
  | field (err : Error)
  | malformed (reason : String)
  | unsupported (feature : String)
  deriving DecidableEq, Repr

abbrev Parser := StateT Cursor (Except Issue)

/-- Use a primitive in a sequential section parser. -/
def field {α : Type} (r : Reader α) : Parser α := fun c =>
  (r c).mapError Issue.field

end Silmaril.Dwarf.Wire
end
