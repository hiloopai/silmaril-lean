module

public import Silmaril.Formats.Xml.Parser.Defs

/-! # XML documents from bytes

`parse?` is a partial function from bytes to namespace-well-formed XML 1.0
documents (`Silmaril.Formats.Xml.Syntax`), meant to be read as the graph
relation `fun bytes doc => parse? bytes = some doc` by a generic bytes-to-AST
parser interface. `parseWithError` reports why an input was rejected.

Decoding (XML 1.0 §4.3.3 and Appendix F):

* a UTF-8 byte order mark is removed; the document must then be UTF-8;
* otherwise the encoding is the one named by the XML declaration, read from the
  ASCII bytes of `<?xml … ?>` (of any length), or UTF-8 when there is none;
* UTF-8 (strict: an ill-formed sequence is a fatal error), ISO-8859-1 (each byte
  is the code point of the same value) and US-ASCII (bytes below `0x80`) are
  supported under the names listed in `encodingOf?`;
* UTF-16 (byte order mark or declaration) and every other encoding are
  rejected with `ErrorKind.unsupportedEncoding`.

Line ends are then normalized (§2.11) and the code points parsed by
`Xml.parseChars`. Nothing is retrieved: an external identifier is recorded only.
-/

@[expose] public section

namespace Silmaril.Formats.Xml

abbrev Bytes := List UInt8

/-- The encodings the decoder implements. -/
inductive Encoding where
  | utf8
  | latin1
  | ascii
  deriving Repr, DecidableEq, Inhabited

/-- The implemented encoding a declared name denotes (IANA names, compared
    ASCII case-insensitively). -/
def encodingOf? (name : String) : Option Encoding :=
  match String.ofList (name.toList.map Char.toLower) with
  | "utf-8" | "utf8" => some .utf8
  | "iso-8859-1" | "iso_8859-1" | "latin1" | "l1" | "iso-ir-100" | "cp819" | "ibm819" => some .latin1
  | "us-ascii" | "ascii" | "ansi_x3.4-1968" | "iso646-us" | "us" => some .ascii
  | _ => none

def latin1Chars (bytes : Bytes) : List Char := bytes.map fun b => Char.ofNat b.toNat

/-- The encoding name of an XML declaration at the start of the bytes, read as
    ASCII (Appendix F). The declaration is read to its `?>` however long it is,
    so the encoding chosen here is the one the full parse later sees. `none`
    when there is no well-formed declaration (the full parse then rejects the
    document) or it has no encoding declaration. -/
def declaredEncoding? (bytes : Bytes) : Option String :=
  let head := latin1Chars bytes
  if "<?xml".toList.isPrefixOf head && (head.drop 5).head?.any isS then
    match (do drop 5; xmlDecl : P XmlDecl).run ⟨head, head.length⟩ with
    | .ok (decl, _) => decl.encoding
    | .error _ => none
  else none

/-- Decode the bytes of a document to code points. -/
def decode (bytes : Bytes) : Except Error (List Char) :=
  let utf8 (body : Bytes) : Except Error (List Char) :=
    match String.fromUTF8? (ByteArray.mk body.toArray) with
    | some s => .ok s.toList
    | none => .error ⟨.invalidUtf8, 0⟩
  match bytes with
  | 0xFE :: 0xFF :: _ | 0xFF :: 0xFE :: _ => .error ⟨.unsupportedEncoding "UTF-16", 0⟩
  | 0xEF :: 0xBB :: 0xBF :: body =>
      match declaredEncoding? body with
      | none => utf8 body
      | some name =>
          if encodingOf? name == some .utf8 then utf8 body
          else .error ⟨.unsupportedEncoding name, 0⟩
  | _ =>
      match declaredEncoding? bytes with
      | none => utf8 bytes
      | some name =>
          match encodingOf? name with
          | some .utf8 => utf8 bytes
          | some .latin1 => .ok (latin1Chars bytes)
          | some .ascii =>
              if bytes.all (· < 0x80) then .ok (latin1Chars bytes)
              else .error ⟨.invalidChar, (bytes.takeWhile (· < 0x80)).length⟩
          | none => .error ⟨.unsupportedEncoding name, 0⟩

/-- Parse a document from bytes, or report the first error. -/
def parseWithError (bytes : Bytes) (limits : Limits := {}) : Except Error Document := do
  let chars ← decode bytes
  parseChars (normalizeLineEnds chars) limits

/-- Parse a namespace-well-formed XML 1.0 document from bytes. -/
def parse? (bytes : Bytes) : Option Document := (parseWithError bytes).toOption

end Silmaril.Formats.Xml
