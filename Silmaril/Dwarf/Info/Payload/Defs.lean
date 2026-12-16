module

public import Silmaril.Dwarf.Info.Decode

/-! # Exact source bytes for DWARF 4/5 form payloads -/

@[expose] public section
namespace Silmaril.Dwarf.Info.Payload

open Wire (Cursor Endian)

/-- Keep the actual LEB digits, including redundant extension groups. -/
def Unsigned (c : Cursor) (n : Nat) (rest : Cursor) : Prop :=
  n < 2 ^ 64 ∧ ∃ ds, Wire.LebField 10 c ds rest ∧ ds.unsigned = n

def Signed (c : Cursor) (n : Int) (rest : Cursor) : Prop :=
  -(2 ^ 63) ≤ n ∧ n < 2 ^ 63 ∧ ∃ ds, Wire.LebField 10 c ds rest ∧ ds.signed = n

def Length (e : Endian) (width : Option Nat) (c : Cursor) (n : Nat) (rest : Cursor) : Prop :=
  match width with
  | some w => Wire.Field e w c n rest
  | none => Unsigned c n rest

/-- Byte relation independent of the parser. The cursors delimit exactly
one payload. A length-prefixed block can contain zero bytes. -/
def Encodes (e : Endian) (l : Layout) (c : Cursor) (v : Value) (rest : Cursor) : Prop :=
  match l with
  | .fixed w => ∃ n, Wire.Field e w c n rest ∧ Value.unsigned n = v
  | .address w => ∃ n, (w ∈ [1, 2, 4, 8] ∧ Wire.Field e w c n rest) ∧ Value.unsigned n = v
  | .unsignedLeb => ∃ n, Unsigned c n rest ∧ Value.unsigned n = v
  | .signedLeb => ∃ n, Signed c n rest ∧ Value.signed n = v
  | .string => ∃ bs, (0 ∉ bs ∧ Wire.AtBytes c.data c.pos (bs ++ [0]) ∧
      Wire.Advanced c rest (bs.length + 1)) ∧ Value.octets bs = v
  | .block w => ∃ n mid slice, Length e w c n mid ∧
      Wire.Partition mid slice rest n ∧ Value.octets slice.bytes = v
  | .empty x => x = v ∧ c = rest

/-- Zero or more ULEB selectors, ending at the first non-indirect form.
There is no fuel parameter in the grammar. -/
inductive Selectors : Nat → Cursor → Nat → Cursor → Prop
  | done {f c} (actual : f ≠ 0x16) : Selectors f c f c
  | next {c g mid f rest} (selector : Unsigned c g mid) (tail : Selectors g mid f rest) :
      Selectors 0x16 c f rest

/-- Separate the abbreviation-supplied constant, DIE selectors and
final version-admissible payload. -/
def AttributeBytes (e : Endian) (h : Header) (s : Spec) (c : Cursor)
    (a : Attribute) (rest : Cursor) : Prop :=
  s.implicitValue.isSome = (s.form == 0x21) ∧ a.name = s.name ∧
    (formClasses h.version a.form).isEmpty = false ∧
    ∃ mid l, Selectors s.form c a.form mid ∧ layout h a.form s.implicitValue = some l ∧
      Encodes e l mid a.value rest

/-- A list in wire order. The final item must be an actual terminator. -/
inductive Declarations {α : Type} (item : Cursor → Option α → Cursor → Prop) :
    Cursor → List α → Cursor → Prop
  | stop {c rest} (term : item c none rest) : Declarations item c [] rest
  | cons {c x mid xs rest} (head : item c (some x) mid)
      (tail : Declarations item mid xs rest) : Declarations item c (x :: xs) rest

/-- An implicit constant is stored here only for declared form 0x21. -/
def SpecBytes (c : Cursor) (s : Option Spec) (rest : Cursor) : Prop :=
  match s with
  | none => ∃ mid, Unsigned c 0 mid ∧ Unsigned mid 0 rest
  | some x => ∃ mid stop, Unsigned c x.name mid ∧ Unsigned mid x.form stop ∧
    match x.implicitValue with
    | some n => x.form = 0x21 ∧ Signed stop n rest
    | none => x.form ≠ 0x21 ∧ stop = rest

/-- The children byte is exactly 0 or 1. The zero code ends the table. -/
def AbbreviationBytes (c : Cursor) (a : Option Abbreviation) (rest : Cursor) : Prop :=
  match a with
  | none => Unsigned c 0 rest
  | some x => ∃ i j k, x.code ≠ 0 ∧ Unsigned c x.code i ∧ Unsigned i x.tag j ∧
    Wire.Field .little 1 j (if x.children then 1 else 0) k ∧ Declarations SpecBytes k x.specs rest

/-- Exclude the paired terminator as an ordinary specification.
This strengthening makes the wire grammar unambiguous even without a version. -/
def TableBytes (c : Cursor) (xs : List Abbreviation) (rest : Cursor) : Prop :=
  Declarations AbbreviationBytes c xs rest ∧
    ∀ a ∈ xs, ∀ s ∈ a.specs, s.name ≠ 0 ∧ s.form ≠ 0

/-- Pair each specification with one attribute in declaration order.
Adjacent payloads share their boundary cursor, also for zero-byte forms. -/
inductive Attributes (e : Endian) (h : Header) :
    List Spec → Cursor → List Attribute → Cursor → Prop
  | nil {c} : Attributes e h [] c [] c
  | cons {s ss c a mid attrs rest} (head : AttributeBytes e h s c a mid)
      (tail : Attributes e h ss mid attrs rest) : Attributes e h (s :: ss) c (a :: attrs) rest

/-- A DIE's nonzero code selects a declaration from the given table.
A null DIE consists of just the zero code. -/
def EventBytes (e : Endian) (h : Header) (table : List Abbreviation)
    (c : Cursor) (ev : Event) (rest : Cursor) : Prop :=
  match ev with
  | .close start stop => start = c.pos ∧ stop = rest.pos ∧ Unsigned c 0 rest
  | .entry d => d.pos = c.pos ∧ d.stop = rest.pos ∧ d.code ≠ 0 ∧
    ∃ decl ∈ table, decl.code = d.code ∧ decl.tag = d.tag ∧ decl.children = d.children ∧
      ∃ mid, Unsigned c d.code mid ∧ Attributes e h decl.specs mid d.attrs rest

/-- A contiguous sequence of entry and close events ending exactly at
the contribution limit. -/
inductive Events (e : Endian) (h : Header) (table : List Abbreviation) :
    Cursor → List Event → Cursor → Prop
  | done {c} (finished : c.pos = c.limit) : Events e h table c [] c
  | cons {c ev mid es rest} (head : EventBytes e h table c ev mid)
      (tail : Events e h table mid es rest) : Events e h table c (ev :: es) rest

/-- A complete unit's DIE bytes and the abbreviation table they use,
starting at the declared offset in the caller's original section. -/
def UnitBytes (sections : Sections) (e : Endian) (data : ByteArray) (u : DebugUnit) : Prop :=
  ∃ (abbr endAbbr start stop : Cursor) (table : List Abbreviation),
    sections .abbrev = some abbr.data ∧ abbr.pos = u.header.abbrevOffset ∧
    abbr.limit = abbr.data.size ∧ Declarations AbbreviationBytes abbr table endAbbr ∧
    start.data = data ∧ start.pos = u.root.pos ∧ start.limit = u.header.stop ∧
    Events e u.header table start (.entry u.root :: u.body) stop

/-- The payload evidence with an unambiguous abbreviation grammar. -/
def UnitTableBytes (sections : Sections) (e : Endian) (data : ByteArray) (u : DebugUnit) : Prop :=
  ∃ (abbr endAbbr start stop : Cursor) (table : List Abbreviation),
    sections .abbrev = some abbr.data ∧ abbr.pos = u.header.abbrevOffset ∧
    abbr.limit = abbr.data.size ∧ TableBytes abbr table endAbbr ∧
    start.data = data ∧ start.pos = u.root.pos ∧ start.limit = u.header.stop ∧
    Events e u.header table start (.entry u.root :: u.body) stop

/-- Replay the header reader at a decoded unit start without rereading
its DIEs. In v4 the root tag may refine the header kind. -/
def HeaderOrigin (e : Endian) (data : ByteArray) (u : DebugUnit) : Prop :=
  ∃ c fmt body rest raw first,
    c.data = data ∧ c.pos = u.header.id.start ∧ c.limit = data.size ∧
    Read.field (Wire.contribution e) c = .ok ((fmt, body), rest) ∧
    Read.header e fmt u.header.id body = .ok (raw, first) ∧
    first.pos = u.root.pos ∧ raw.infer u.root.tag = u.header

end Silmaril.Dwarf.Info.Payload
