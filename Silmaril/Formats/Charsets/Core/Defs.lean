module

/-!
# Legacy coded character sets: sources, tables and decoders

The common vocabulary of `Silmaril.Formats.Charsets`, the catalog of legacy standardized byte
encodings (ISO/IEC 8859, windows-1252, IBM EBCDIC code pages, UTF-EBCDIC and Shift_JIS):

* `Source`: where a mapping table comes from, a fixed URL with the SHA-256 of its bytes.
  `scripts/charsets/generate.py` checks the hash before it reads the file and renders the
  `Mapping` modules of each charset from it; tables are never edited by hand.
* `SingleByte`: a single-byte coded character set as a 256-entry decoding table. A byte maps to
  a code point, or to `undef` (`0x110000`, never a scalar value) when the table leaves it
  unassigned. Its decoders are `decodeByte` (one `UInt8`), `decode` (a whole byte list, failing on
  the first unassigned byte) and `toCodewordDecoder`; `encode` goes back.
* `CodewordDecoder`: a variable-length decoder given by `next`, which reads one codeword from the
  front of the input and must consume at least one byte (`next_lt`). `decodeChars` and `decode`
  read whole texts; `codeword` decodes exactly one codeword.
* Coverage: `definedBytes`, `undefinedBytes`, `repertoire`, `differingBytes`, `isTotal`,
  `isInjective` (no two bytes share a character, so `encodeChar` is the inverse of `decodeByte`),
  `isLatin1Permutation` and `transcodeByte` (byte renaming between two tables). The Boolean
  checks walk the table once, so the kernel decides them on the generated tables.

Every whole-text decoder here has the shape `List UInt8 → Option String`, the planned
`Silmaril.Formats.TextDecoder.ByteTextDecoder`; `SingleByte.decode` and `CodewordDecoder.decode`
are the bridges to that interface once it lands. Decoding is strict: there is no replacement
character, and an unassigned byte or an ill-formed or truncated sequence makes the whole
decode `none`.

Lemmas: `Silmaril.Formats.Charsets.Core.Thms`.
-/

@[expose] public section

namespace Silmaril.Formats.Charsets

/-- A fixed, published mapping table: its title, a URL that does not move (a versioned path or a
commit-pinned raw file), the table version or commit, and the SHA-256 of the file. -/
structure Source where
  /-- The publisher's title for the table. -/
  title : String
  /-- A fixed URL of the file. -/
  url : String
  /-- The table version and date, or the pinned commit or release. -/
  version : String
  /-- SHA-256 of the file's bytes (checked by `scripts/charsets/generate.py`). -/
  sha256 : String
  deriving Repr, DecidableEq

/-- The code of an unassigned table entry: `0x110000`, beyond the code space, so never a `Char`. -/
def undef : Nat := 0x110000

/-- The character with code point `n`, when `n` is a Unicode scalar value. -/
def scalar? (n : Nat) : Option Char :=
  if h : n.isValidChar then some (Char.ofNatAux n h) else none

/-- A digest of a list of `(codeword, code point)` pairs, computed identically by
`scripts/charsets/generate.py` from the source files: a whole-table cross-check of a decoder. -/
def digest (pairs : List (Nat × Nat)) : Nat :=
  pairs.foldl (fun h p => (h * 1000003 + p.1 * 0x110000 + p.2 + 1) % (2 ^ 61 - 1)) 0

/-- The bytes of a byte sequence as one number, big-endian (`[0x81, 0x40] ↦ 0x8140`). -/
def codewordValue (w : List UInt8) : Nat := w.foldl (fun n b => n * 256 + b.toNat) 0

/-- A single-byte coded character set: byte `b` decodes to the character with code point
`codes[b]`, and is unassigned when that is not a scalar value (`undef`). -/
structure SingleByte where
  /-- The charset's registered name. -/
  name : String
  /-- The table it was generated from. -/
  source : Source
  /-- The code point of each byte `0..255`, in byte order. -/
  codes : Array Nat

/-- A variable-length byte decoder: `next` reads one codeword from the front of the input and
returns its character and the rest of the input, or fails. It consumes at least one byte. -/
structure CodewordDecoder where
  /-- The encoding and profile, e.g. `"Shift_JIS (WHATWG)"`. -/
  name : String
  /-- Read one codeword. -/
  next : List UInt8 → Option (Char × List UInt8)
  /-- Every successful step consumes input. -/
  next_lt : ∀ {bs c rest}, next bs = some (c, rest) → rest.length < bs.length

namespace CodewordDecoder

/-- Decode a whole byte list, codeword by codeword; `none` if any step fails. -/
def decodeChars (d : CodewordDecoder) (bs : List UInt8) : Option (List Char) :=
  if bs.isEmpty then some [] else
    match _h : d.next bs with
    | none => none
    | some (c, rest) => (d.decodeChars rest).map (c :: ·)
termination_by bs.length
decreasing_by exact d.next_lt _h

/-- Decode a whole byte list to a string (a `ByteTextDecoder`). -/
def decode (d : CodewordDecoder) (bs : List UInt8) : Option String :=
  (d.decodeChars bs).map String.ofList

/-- Decode exactly one codeword: `w` must be one complete codeword and nothing more. -/
def codeword (d : CodewordDecoder) (w : List UInt8) : Option Char :=
  match d.next w with
  | some (c, []) => some c
  | _ => none

/-- The `(codeword value, code point)` pairs of the candidate codewords that decode, in order:
the input of `digest`. -/
def mappingPairs (d : CodewordDecoder) (candidates : List (List UInt8)) : List (Nat × Nat) :=
  candidates.filterMap fun w => (d.codeword w).map fun c => (codewordValue w, c.toNat)

end CodewordDecoder

namespace SingleByte

/-- The code point of byte `i` (`undef` past the table). -/
def codeAt (t : SingleByte) (i : Nat) : Nat := t.codes.getD i undef

/-- The `UInt8` decoder: the character of one byte, if the table assigns one. -/
def decodeByte (t : SingleByte) (b : UInt8) : Option Char := scalar? (t.codeAt b.toNat)

/-- The whole-text decoder: every byte must be assigned. -/
def decode (t : SingleByte) (bs : List UInt8) : Option String :=
  (bs.mapM t.decodeByte).map String.ofList

/-! The coverage checks below walk the list of entries once, so that the kernel decides them in
linear time on the generated tables. -/

/-- The bytes the table assigns, in increasing order. -/
def definedBytes (t : SingleByte) : List UInt8 :=
  (t.codes.toList.zipIdx.filter fun p => (scalar? p.1).isSome).map (·.2.toUInt8)

/-- The bytes the table leaves unassigned, in increasing order. -/
def undefinedBytes (t : SingleByte) : List UInt8 :=
  (t.codes.toList.zipIdx.filter fun p => (scalar? p.1).isNone).map (·.2.toUInt8)

/-- The characters the table assigns, in byte order. -/
def repertoire (t : SingleByte) : List Char := t.codes.toList.filterMap scalar?

/-- The table has 256 entries and assigns every byte. -/
def isTotal (t : SingleByte) : Bool :=
  t.codes.size == 256 && t.codes.toList.all fun n => (scalar? n).isSome

/-- One step of the injectivity check: `s` has bit `n` set for each code point `n` seen so far;
fail on a code point seen twice, and skip unassigned entries. -/
def seenStep (acc : Option Nat) (n : Nat) : Option Nat :=
  acc.bind fun s =>
    if (scalar? n).isSome then (if s.testBit n then none else some (s ||| 2 ^ n)) else some s

/-- No character is assigned to two bytes: a bitmap of the code points seen so far
(`nodup_of_isInjective`, `Core.Thms`). -/
def isInjective (t : SingleByte) : Bool := (t.codes.toList.foldl seenStep (some 0)).isSome

/-- The table is a permutation of ISO/IEC 8859-1: it assigns every byte, injectively, to a
code point `U+0000..U+00FF`. Then every such character has exactly one byte
(`exists_decodeByte_of_isLatin1Permutation`, `Core.Thms`). -/
def isLatin1Permutation (t : SingleByte) : Bool :=
  t.isTotal && t.isInjective && t.codes.toList.all (· < 256)

/-- The bytes on which two tables differ, in increasing order. -/
def differingBytes (t u : SingleByte) : List UInt8 :=
  ((t.codes.toList.zip u.codes.toList).zipIdx.filter fun p => p.1.1 != p.1.2).map (·.2.toUInt8)

/-- The (first) byte that decodes to `c`. -/
def encodeChar (t : SingleByte) (c : Char) : Option UInt8 :=
  (t.codes.toList.findIdx? (· == c.toNat)).map Nat.toUInt8

/-- Encode a string byte by byte; `none` if a character is outside the repertoire. -/
def encode (t : SingleByte) (s : String) : Option (List UInt8) := s.toList.mapM t.encodeChar

/-- Byte renaming: the byte of `dst` for the character that byte `b` has in `src`. -/
def transcodeByte (src dst : SingleByte) (b : UInt8) : Option UInt8 :=
  src.decodeByte b >>= dst.encodeChar

/-- Transcode a byte list between two single-byte charsets. -/
def transcode (src dst : SingleByte) (bs : List UInt8) : Option (List UInt8) :=
  bs.mapM (transcodeByte src dst)

/-- The table as a codeword decoder: every codeword is one byte. -/
def toCodewordDecoder (t : SingleByte) : CodewordDecoder where
  name := t.name
  next
    | [] => none
    | b :: rest => (t.decodeByte b).map (·, rest)
  next_lt {bs c rest} h := by
    cases bs with
    | nil => simp at h
    | cons b bs => simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h; grind

/-- The single-byte codewords `[0x00] … [0xFF]`. -/
def allBytes : List (List UInt8) := (List.range 256).map fun i => [i.toUInt8]

end SingleByte

end Silmaril.Formats.Charsets

end
