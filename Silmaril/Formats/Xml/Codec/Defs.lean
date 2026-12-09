module

public import Silmaril.Formats.Xml.Defs
public import Silmaril.Formats.Xml.Adapter.Defs
public import Silmaril.Formats.Parser.Encoding.Defs
public import Silmaril.Formats.Parser.Per.Defs
public import Silmaril.Formats.PER.Defs

/-! # XML as a format over bytes and text: carriers, codecs and their PERs

The XML AST `Silmaril.Formats.Xml.Document` is reached from two carriers:

* **bytes** (`Bytes`), through XML's own decoding (`Xml.decode`: byte order
  mark, encoding declaration, UTF-8 / ISO-8859-1 / US-ASCII, UTF-16 rejected),
  then `Xml.parseChars`. This is `Xml.parse?` unchanged.
* **text** (`String`), already decoded code points, read by `Xml.parseChars`
  after line-end normalization. An encoding declaration in the text is parsed
  and recorded but not consulted: the text is already decoded.

Both directions are partial decoders; there is no XML serializer, so nothing
here is an encoder. The relations are `Silmaril.Formats.Parser.ParseAST`s
(`documentBytes`, `documentText`, `textBytes`), so the induced PERs of
`Silmaril.Formats.Parser.Per` apply. The laws are in `Codec.Thms`.

**Document and fragment.** `documentBytes`/`documentText` read a whole
document `[1]`: optional XML declaration and doctype, exactly one root
element. `fragmentText`/`fragmentBytes` read element content `[43]` (any
sequence of character data, elements, CDATA sections, comments and processing
instructions) by parsing it inside the fixed wrapper element `<fragment>`, with
no namespace in scope except `xml`. A fragment carries no XML declaration, so
its bytes are always read as UTF-8.

**Syntax and normalized values.** The syntax PERs relate carrier values with
the same `Document` (or node list): qualified names as written, namespace
declarations, CDATA-versus-text, comments and processing instructions are all
observable. The normalized PERs relate carrier values with the same
`normalize` image: Clark-notation expanded names (`{uri}local`), attributes
sorted by expanded name, namespace declarations dropped, CDATA read as text,
adjacent text merged and empty text dropped, comments and processing
instructions dropped. The normalized carrier reuses `Xml.Adapter.Plain`.

**Encodings.** `Utf8Baseline` is the subdomain of bytes on which XML decoding
is plain strict UTF-8 (`Silmaril.Unicode.utf8?`): no UTF-8 byte order mark and
an encoding declaration that is absent or names UTF-8. ISO-8859-1 and US-ASCII
documents are accepted by `documentBytes` outside the baseline; UTF-16 is
rejected everywhere.

**Invalid inputs** (ill-formed UTF-8, unsupported encodings, well-formedness
and namespace errors, depth limits) have no parse, so every PER here leaves
them outside its domain.
-/

@[expose] public section

namespace Silmaril.Formats.Xml.Codec

open Silmaril.Formats.Parser
open Silmaril.Formats.Xml.Adapter (Plain)

/-! ## Decoders -/

/-- A document from decoded text: §2.11 line-end normalization, then `parseChars`. -/
def parseText? (s : String) : Option Document :=
  (parseChars (normalizeLineEnds s.toList)).toOption

/-- The text XML decoding gives to a byte document (`Xml.decode`). -/
def decodeText? (b : Bytes) : Option String :=
  (decode b).toOption.map String.ofList

/-! ## The UTF-8 baseline subdomain of bytes -/

/-- The UTF-8 byte order mark `EF BB BF`. -/
def utf8Bom : Bytes := [0xEF, 0xBB, 0xBF]

/-- The bytes start with a UTF-8 byte order mark. -/
def HasBom (b : Bytes) : Bool := utf8Bom.isPrefixOf b

/-- The encoding declaration at the start of the bytes is absent or names UTF-8. -/
def DeclaresUtf8 (b : Bytes) : Bool :=
  match declaredEncoding? b with
  | none => true
  | some name => encodingOf? name == some .utf8

/-- Bytes on which XML decoding is plain strict UTF-8: no byte order mark, and
    no encoding declaration other than UTF-8. -/
def Utf8Baseline (b : Bytes) : Bool := !HasBom b && DeclaresUtf8 b

/-! ## Relations -/

/-- Bytes to documents: `Xml.parse?`. -/
def documentBytes : BytesParse Document := ParseAST.ofPartial parse?

/-- Text to documents. -/
def documentText : StringParse Document := ParseAST.ofPartial parseText?

/-- Bytes to text: XML decoding as a carrier parser. -/
def textBytes : BytesParse String := ParseAST.ofPartial decodeText?

/-! ## Fragments -/

/-- The wrapper a fragment is parsed in. -/
def fragmentOpen : String := "<fragment>"

/-- The end tag of the wrapper. -/
def fragmentClose : String := "</fragment>"

/-- Element content from text: the children of the wrapper element. -/
def parseFragmentText? (s : String) : Option (List Node) :=
  (parseText? (fragmentOpen ++ s ++ fragmentClose)).map (·.root.children)

/-- Element content from bytes, read as UTF-8 (a fragment has no XML declaration). -/
def parseFragmentBytes? (b : Bytes) : Option (List Node) :=
  (parse? (Silmaril.Unicode.utf8 fragmentOpen ++ b ++ Silmaril.Unicode.utf8 fragmentClose)).map
    (·.root.children)

/-- Text to element content. -/
def fragmentText : StringParse (List Node) := ParseAST.ofPartial parseFragmentText?

/-- Bytes to element content. -/
def fragmentBytes : BytesParse (List Node) := ParseAST.ofPartial parseFragmentBytes?

/-! ## Normalized values -/

/-- An expanded name in Clark notation: `{uri}local`, or `local` in no namespace. -/
def clark (n : ExpandedName) : String :=
  match n.ns with
  | none => n.localPart
  | some uri => "{" ++ uri ++ "}" ++ n.localPart

/-- Lexicographic order of code point lists (structural, so the kernel evaluates it). -/
def charsLe : List Char → List Char → Bool
  | [], _ => true
  | _ :: _, [] => false
  | c :: cs, d :: ds => c.val < d.val || (c == d && charsLe cs ds)

/-- Insert an attribute into a list sorted by name. -/
def insertAttr (a : String × String) : List (String × String) → List (String × String)
  | [] => [a]
  | b :: bs => if charsLe a.1.toList b.1.toList then a :: b :: bs else b :: insertAttr a bs

/-- Sort attributes by name (insertion sort, structural). -/
def sortAttrs : List (String × String) → List (String × String)
  | [] => []
  | a :: as => insertAttr a (sortAttrs as)

/-- Merge adjacent text nodes and drop empty ones. -/
def mergeText : List Plain → List Plain
  | [] => []
  | .text v :: rest =>
      match mergeText rest with
      | .text w :: rest' => .text (v ++ w) :: rest'
      | rest' => if v.isEmpty then rest' else .text v :: rest'
  | p :: rest => p :: mergeText rest

mutual
/-- The normalized value of an element. -/
def normElement : Element → Plain
  | .mk _ n _ attrs children =>
      .element (clark n) (sortAttrs (attrs.map fun a => (clark a.name, a.value)))
        (mergeText (normNodes children))

/-- Normalized content before text merging. -/
def normNodes : List Node → List Plain
  | [] => []
  | .element e :: rest => normElement e :: normNodes rest
  | .text v :: rest | .cdata v :: rest => .text v :: normNodes rest
  | .comment _ :: rest | .pi _ _ :: rest => normNodes rest
end

/-- The normalized value of a document: its root element. -/
def normalize (d : Document) : Plain := normElement d.root

/-- The normalized value of element content. -/
def normalizeFragment (ns : List Node) : List Plain := mergeText (normNodes ns)

/-! ## PERs

Syntax PERs are `PER.ofDecoder` (same AST); normalized PERs are
`PER.decodePull` of the kernel of the normalization (same normalized value). -/

/-- Bytes with the same document. -/
def documentBytesPER : PER Bytes := PER.ofDecoder parse?

/-- Bytes with the same normalized document. -/
def documentBytesNormPER : PER Bytes := PER.decodePull (PER.kernel normalize) parse?

/-- Text with the same document. -/
def documentTextPER : PER String := PER.ofDecoder parseText?

/-- Text with the same normalized document. -/
def documentTextNormPER : PER String := PER.decodePull (PER.kernel normalize) parseText?

/-- Text with the same element content. -/
def fragmentTextPER : PER String := PER.ofDecoder parseFragmentText?

/-- Text with the same normalized element content. -/
def fragmentTextNormPER : PER String := PER.decodePull (PER.kernel normalizeFragment) parseFragmentText?

/-- Bytes with the same element content. -/
def fragmentBytesPER : PER Bytes := PER.ofDecoder parseFragmentBytes?

/-! ## Objects of the PER category of `Silmaril.Formats.Parser.Per` -/

/-- Strings whose UTF-8 encoding is in the baseline. -/
def TextBaseline (s : String) : Prop := Utf8Baseline (Silmaril.Unicode.utf8 s) = true

instance : DecidablePred TextBaseline := fun _ => inferInstanceAs (Decidable (_ = true))

/-- The document PER of text, restricted to strings whose UTF-8 encoding is in the baseline. -/
def baselineTextPER : CarrierPER String where
  rel s t := TextBaseline s ∧ TextBaseline t ∧ ParseAST.per documentText s t
  symm := fun _ _ ⟨hs, ht, h⟩ => ⟨ht, hs, Std.Symm.symm _ _ h⟩
  trans := fun _ _ _ ⟨hs, _, h⟩ ⟨_, hr, h'⟩ => ⟨hs, hr, IsTrans.trans _ _ _ h h'⟩

/-- Bytes with their generated document PER. -/
def bytesObj : PerObj := ⟨Bytes, ParseAST.perOf documentBytes⟩

/-- Text with its generated document PER. -/
def textObj : PerObj := ⟨String, ParseAST.perOf documentText⟩

/-- UTF-8 baseline text. -/
def baselineTextObj : PerObj := ⟨String, baselineTextPER⟩

end Silmaril.Formats.Xml.Codec
