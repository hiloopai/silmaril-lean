module

public import Silmaril.Formats.Email.Mime.Transfer

/-! # RFC 2047 §§2, 5–7. One IMF-supplied candidate

The caller supplies a whole token and its two actual neighbours after header
tokenization. A field-wide prohibition (e.g. Received) overrides an apparent
local phrase or comment. The lexical rules apply to exact wire octets. -/

@[expose] public section

namespace Silmaril.Formats.Email.Mime.EncodedWord

abbrev Octets := Transfer.Octets

inductive Context where
  | unstructured | phrase | comment
  | addrSpec | quotedString | received | mimeParameter | otherStructured
  deriving DecidableEq, Repr

inductive Side where
  | fieldEdge | linearWhitespace
  /-- A structural boundary supplied by the comment grammar, e.g. its opening parenthesis. -/
  | commentSyntax
  /-- A separate phrase word or special immediately abuts this complete IMF word. -/
  | phraseToken
  /-- The proposed boundary cuts an uninterrupted text run or atom. -/
  | joined
  deriving DecidableEq, Repr

structure Site where
  context : Context
  left : Side
  right : Side
  deriving DecidableEq, Repr

inductive Role where
  | generate | receive
  deriving DecidableEq, Repr

def Side.permits (role : Role) (ctx : Context) : Side → Bool
  | .fieldEdge | .linearWhitespace => true
  | .commentSyntax => ctx == .comment
  | .phraseToken => ctx == .phrase && role == .receive
  | .joined => false

def Site.permits (role : Role) (s : Site) : Bool :=
  match s.context with
  | .unstructured | .phrase | .comment =>
    s.left.permits role s.context && s.right.permits role s.context
  | _ => false

def graphic (b : UInt8) : Bool := 33 ≤ b && b ≤ 126

/-- The §2 especials, including dot and backslash (verified EID 506). -/
def tokenChar (b : UInt8) : Bool :=
  graphic b && !("()<>@,;:\\\"/[]?.=".toUTF8.data.toList.contains b)

def textChar (b : UInt8) : Bool := graphic b && b != 63

structure Fields where
  charset : Octets
  encoding : Octets
  content : Octets
  deriving DecidableEq, Repr

/-- Four question-mark delimiters separate the exact five parts. -/
def Fields.parts (f : Fields) : List Octets := [[61], f.charset, f.encoding, f.content, [61]]

def Fields.wire (f : Fields) : Octets := [63].intercalate f.parts

def Fields.lexical (f : Fields) : Bool :=
  !f.charset.isEmpty && f.charset.all tokenChar &&
  !f.encoding.isEmpty && f.encoding.all tokenChar &&
  !f.content.isEmpty && f.content.all textChar

/-- §2 recognition of an entire candidate, including both delimiters in the bound. -/
def fields? (wire : Octets) : Option Fields :=
  if wire.length ≤ 75 then
    match wire.splitOn 63 with
    | [[61], cs, enc, content, [61]] =>
      let f := Fields.mk cs enc content
      if f.lexical then some f else none
    | _ => none
  else none

/-- §7 reserves even malformed lookalikes in eligible sender text/ctext/words.
The IMF caller supplies the whole non-whitespace run or phrase word. -/
def reservedLiteral (ctx : Context) (wire : Octets) : Bool :=
  match ctx with
  | .unstructured | .phrase | .comment =>
    wire.all graphic && [61, 63].isPrefixOf wire && [63, 61].isSuffixOf wire
  | _ => false

/-- §2 sender limit for a field containing encoded-words. Pass the entire
folded field, including field name, colon and continuation WSP. CRLF separates
physical lines. The enclosing IMF grammar checks the legality of each fold. -/
def fitsWordField (field : Octets) : Bool :=
  (Transfer.physicalLines field).all (fun line => line.length ≤ 76)

end Silmaril.Formats.Email.Mime.EncodedWord
