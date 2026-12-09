module

public import Silmaril.Formats.JsonSchema.Defs
public import Silmaril.Formats.JsonWire.Defs
public import Silmaril.Formats.Cbor.Drisl.Model.Defs

/-!
# JSON Schema over the DASL data model

The DASL data model (DRISL, `drisl` in `references.bib`) is the JSON data model plus two atoms:
byte strings and tag-42 CID links. `Atom Link` adds them as instance leaves; the CID type is a
parameter (`Cbor.Drisl.Cid profile` from the DRISL reader).

**Type names.** Validation §6.1.1 names only the JSON types; Core §4.2.3 lets a vocabulary extend
the data model. This dialect names the new atoms with the AT Lexicon names `"bytes"` and
`"cid-link"`, which the MASL and Web Tiles lexicons already use. This is an extension, not part
of any published JSON Schema dialect.
No JSON instance satisfies them, so `Dialect.json` embeds into `dialect` (`embedsJson`), and
every JSON schema means the same on JSON data in both models (`Thms.valid_dasl_iff_json`).

**Numbers.** DRISL integers and finite 64-bit floats become their exact rational values. JSON
Schema compares numbers by value and calls `1.0` an integer (Validation §6.1.1), so a schema
cannot distinguish a DRISL integer from a DRISL float of the same value, although their
encodings, and hence their CIDs, differ.

**Readers.** `ofJsonWire?` reads the repository's RFC 8259 AST (`JsonWire.parse?`) and
`ofDrisl` reads a decoded DRISL value (`Cbor.Drisl.parseCbor?`). JSON strings are UTF-16 code
units; a string or name with an unpaired surrogate has no code-point reading (Core §4.2.1), so
`ofJsonWire?` fails on it. Neither reader removes duplicate names; DRISL's reader has already
rejected them, while for JSON unique names are the caller's obligation.
-/

@[expose] public section

namespace Silmaril.Formats.JsonSchema.Dasl

open Silmaril.Formats

/-- The DASL atoms JSON lacks: byte strings and CID links. -/
inductive Atom (Link : Type) where
  | bytes (value : List UInt8)
  | link (cid : Link)
  deriving DecidableEq

/-- A DASL instance. -/
abbrev Value (Link : Type) := Inst (Atom Link)

/-- The DASL dialect: `bytes` and `cid-link` leaf types, and a regular-expression oracle. -/
def dialect {Link : Type} (regex : String → String → Option Bool) : Dialect (Atom Link) where
  leafTypes
    | .bytes _ => ["bytes"]
    | .link _ => ["cid-link"]
  regex := regex

/-- JSON's leafless dialect embeds into the DASL dialect. -/
theorem embedsJson {Link : Type} (regex : String → String → Option Bool) :
    (Dialect.json regex).Embeds (dialect (Link := Link) regex) Empty.elim :=
  ⟨fun x => x.elim, fun x => x.elim, rfl⟩

/-- The exact value of a JSON decimal. Negative zero is zero. -/
def decimalRat (d : JsonWire.Decimal) : Rat :=
  let magnitude : Rat := if d.exponent ≥ 0 then (d.coefficient * 10 ^ d.exponent.toNat : Nat)
    else (d.coefficient : Rat) / ((10 ^ d.exponent.natAbs : Nat) : Rat)
  if d.negative then -magnitude else magnitude

/-- The exact value of a DRISL number. -/
def numberRat : Cbor.Drisl.Number → Rat
  | .integer i => i.toInt
  | .float bits => decimalRat (Cbor.Drisl.floatDecimal bits)

/-- Read a JSON array tail, object tail or value; the output type follows the sort. -/
abbrev Out (X : Type) : JsonIx → Type
  | .val => Inst X
  | .arr => List (Inst X)
  | .obj => List (String × Inst X)

/-- Read raw JSON-shaped syntax, given readings of its names and scalars. -/
def ofRaw? {K S X : Type} (key : K → Option String) (scalar : S → Option (Inst X)) :
    {i : JsonIx} → RawSyn K S i → Option (Out X i)
  | _, .scalar s => scalar s
  | _, .list xs => Inst.array <$> ofRaw? key scalar xs
  | _, .map ms => Inst.object <$> ofRaw? key scalar ms
  | _, .nil => some []
  | _, .cons x xs => return (← ofRaw? key scalar x) :: (← ofRaw? key scalar xs)
  | _, .objNil => some []
  | _, .objCons k x ms =>
      return (← key k, ← ofRaw? key scalar x) :: (← ofRaw? key scalar ms)

/-- A JSON scalar of the RFC 8259 AST. -/
def jsonScalar? : JsonWire.Scalar JsonWire.Decimal → Option Json
  | none => some .null
  | some (.bool b) => some (.bool b)
  | some (.number d) => some (.number (decimalRat d))
  | some (.string us) => Inst.string <$> JsonWire.unitsString? us

/-- A JSON instance from the repository's RFC 8259 AST; `none` on unpaired surrogates. -/
def ofJsonWire? (ast : JsonWire.Ast) : Option Json :=
  ofRaw? JsonWire.unitsString? jsonScalar? ast

/-- A DRISL scalar. -/
def drislScalar {Link : Type} : Cbor.Drisl.Scalar Cbor.Drisl.Number Link → Value Link
  | .data .null => .null
  | .data (.bool b) => .bool b
  | .data (.string s) => .string s
  | .data (.number n) => .number (numberRat n)
  | .data (.bytes b) => .leaf (.bytes b)
  | .link cid => .leaf (.link cid)

/-- A DASL instance from a decoded DRISL value. It is never `none` (`Thms.ofDrisl_isSome`). -/
def ofDrisl? {Link : Type} (value : Cbor.Drisl.Ordered Link) : Option (Value Link) :=
  ofRaw? some (some ∘ drislScalar) value

/-- Parse RFC 8259 bytes and validate them against `doc`. -/
def validateJsonBytes (D : Dialect Empty) (doc : Document) (fuel : Nat) (bytes : Bytes) :
    Option Bool :=
  (JsonWire.parse? bytes).bind ofJsonWire? |>.bind (validate D doc fuel)

/-- Decode deterministic DRISL bytes with CID profile `profile` and validate them. -/
def validateDrislBytes (profile : Cbor.Drisl.CidProfile)
    (D : Dialect (Atom (Cbor.Drisl.Cid profile)))
    (doc : Document) (fuel : Nat) (bytes : List UInt8) : Option Bool :=
  (Cbor.Drisl.parseCbor? Cbor.Drisl.drislCbor (Cbor.Drisl.Cid.codec profile) bytes).bind ofDrisl?
    |>.bind (validate D doc fuel)

end Silmaril.Formats.JsonSchema.Dasl
