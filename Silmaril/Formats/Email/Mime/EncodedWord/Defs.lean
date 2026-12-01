module

public import Silmaril.Formats.Email.Mime.EncodedWord.Content
public import Silmaril.Encoding.Unicode

/-! # RFC 2047 words as placed, charset-labelled text -/

@[expose] public section

namespace Silmaril.Formats.Email.Mime.EncodedWord

inductive Charset where
  | usAscii | utf8 | latin1
  deriving DecidableEq, Repr

def Charset.label : Charset → Octets
  | .usAscii => Unicode.utf8 "US-ASCII"
  | .utf8 => Unicode.utf8 "UTF-8"
  | .latin1 => Unicode.utf8 "ISO-8859-1"

def charsetName (label : Octets) : String :=
  String.ofList ((widen label).map Char.toLower)

/-- Called after the §2 token check. A lexical token alone establishes neither
registration nor a character mapping. -/
def charset? (label : Octets) : Option Charset :=
  match charsetName label with
  | "us-ascii" => some .usAscii
  | "utf-8" => some .utf8
  | "iso-8859-1" | "iso-ir-100" | "iso_8859-1" | "latin1" | "l1"
  | "ibm819" | "cp819" | "csisolatin1" => some .latin1
  | _ => none

/-- Each call starts and finishes within one word. No cross-word decoder state. -/
def Charset.interpret (cs : Charset) (p : Octets) : Option String :=
  match cs with
  | .usAscii => if p.all (· < 128) then some (Unicode.latin1 p) else none
  | .latin1 => some (Unicode.latin1 p)
  | .utf8 => Unicode.utf8? p

structure Value where
  charset : Octets
  octets : Octets
  text : String
  deriving DecidableEq, Repr

/-- An independent wire grammar composed with a per-word charset interpretation. -/
def Decodes (s : Site) : EncRel Octets Value := fun wire v =>
  ∃ f : Fields, ∃ m : Method, ∃ cs : Charset,
    s.permits .receive ∧ wire = f.wire ∧ wire.length ≤ 75 ∧ f.lexical ∧
    method? f.encoding = some m ∧ f.charset = v.charset ∧
    Content s.context m f.content v.octets ∧
    charset? f.charset = some cs ∧ cs.interpret v.octets = some v.text

inductive Result where
  | ordinary
  | unsupportedEncoding (encoding : Octets)
  | malformedContent
  | unsupportedCharset (charset payload : Octets)
  | invalidCharacters (charset payload : Octets)
  | decoded (value : Value)
  deriving DecidableEq, Repr

/-- §6. A total, token-local result. The caller retains the original wire on
every branch, including ordinary tokens and recognized but undisplayable words. -/
def receive (s : Site) (wire : Octets) : Result := Id.run do
  unless s.permits .receive do return .ordinary
  let some f := fields? wire | return .ordinary
  let some m := method? f.encoding | return .unsupportedEncoding f.encoding
  let some p := decodeContent? s.context m f.content | return .malformedContent
  let some cs := charset? f.charset | return .unsupportedCharset f.charset p
  let some t := cs.interpret p | return .invalidCharacters f.charset p
  return .decoded ⟨f.charset, p, t⟩

/-- Generate one self-contained word. Failure means that this candidate, as a
whole, cannot be emitted by this sender. A caller splitting text supplies whole
characters to each invocation and checks the resulting physical lines. -/
def generate? (s : Site) (cs : Charset) (m : Method) (p : Octets) : Option Octets := do
  guard (s.permits .generate)
  let _ ← cs.interpret p
  let f := Fields.mk cs.label m.label (encodeContent m p)
  guard (f.lexical && f.wire.length ≤ 75)
  return f.wire

/-- Ordinary raw bytes and display text have different types of observation.
Display text can contain controls or IMF specials and requires presentation
appropriate to the output device. -/
inductive Display where
  | source (wire : Octets)
  | text (value : String)
  deriving DecidableEq, Repr

/-- Registered names and token aliases for the other numbered ISO-8859 sets.
The IANA rows and snapshot hash are cited in the module README. -/
def needsAsciiSubsetDisplay (label : Octets) : Bool :=
  ["iso-8859-2", "iso-ir-101", "iso_8859-2", "latin2", "l2", "csisolatin2",
   "iso-8859-3", "iso-ir-109", "iso_8859-3", "latin3", "l3", "csisolatin3",
   "iso-8859-4", "iso-ir-110", "iso_8859-4", "latin4", "l4", "csisolatin4",
   "iso-8859-5", "iso-ir-144", "iso_8859-5", "cyrillic", "csisolatincyrillic",
   "iso-8859-6", "iso-ir-127", "iso_8859-6", "ecma-114", "asmo-708", "arabic", "csisolatinarabic",
   "iso-8859-7", "iso-ir-126", "iso_8859-7", "elot_928", "ecma-118", "greek", "greek8", "csisolatingreek",
   "iso-8859-8", "iso-ir-138", "iso_8859-8", "hebrew", "csisolatinhebrew",
   "iso-8859-9", "iso-ir-148", "iso_8859-9", "latin5", "l5", "csisolatin5",
   "iso-8859-10", "iso-ir-157", "l6", "csisolatin6", "latin6",
   "tis-620", "cstis620", "iso-8859-11",
   "iso-8859-13", "csiso885913",
   "iso-8859-14", "iso-ir-199", "iso_8859-14", "latin8", "iso-celtic", "l8", "csiso885914",
   "iso-8859-15", "iso_8859-15", "latin-9", "csiso885915",
   "iso-8859-16", "iso-ir-226", "iso_8859-16", "latin10", "l10", "csiso885916",
   "iso-8859-6-e", "iso_8859-6-e", "csiso88596e",
   "iso-8859-6-i", "iso_8859-6-i", "csiso88596i",
   "iso-8859-8-e", "iso_8859-8-e", "csiso88598e",
   "iso-8859-8-i", "iso_8859-8-i", "csiso88598i"].contains (charsetName label)

/-- §7 display fallback. Each unknown high octet occupies one replacement
position. The original charset and octets remain available in `Result`. -/
def asciiSubsetDisplay (payload : Octets) : String :=
  String.ofList (payload.map fun b => if b < 128 then Char.ofNat b.toNat else '�')

def Result.display (wire : Octets) : Result → Display
  | .decoded v => .text v.text
  | .unsupportedCharset cs p => if needsAsciiSubsetDisplay cs then .text (asciiSubsetDisplay p) else .source wire
  | _ => .source wire

/-- A maximal, nonempty sequence of SP/HTAB and folds of CRLF followed by WSP. -/
def linearWhitespace (w : Octets) : Bool := !w.isEmpty && go w where
  go : Octets → Bool
    | [] => true
    | 13 :: 10 :: b :: rest => Transfer.QP.wsp b && go rest
    | b :: rest => Transfer.QP.wsp b && go rest

/-- §6.2 display of the complete gap between neighbouring supplied tokens.
Recognition uses §2 syntax independently of charset display.
The IMF caller owns unfolding of retained gaps. -/
def displayGap (left : Result) (gap : Octets) (right : Result) : Octets :=
  if left != .ordinary && right != .ordinary && linearWhitespace gap then [] else gap

/-- Display a run of whole candidates in one syntactic context. Supply the
two exterior edges, the first token and then (exact intervening gap, token)
pairs. Interior boundaries are derived from the wire. A malformed separator
stays visible and cannot establish an LWS boundary for the neighbouring words. -/
def displayRun (ctx : Context) (left right : Side) (first : Octets)
    (rest : List (Octets × Octets)) : List Display :=
  go left .ordinary [] first rest
where
  go (before : Side) (previous : Result) (gap current : Octets)
      (tail : List (Octets × Octets)) : List Display :=
    let after := match tail with
      | [] => right
      | (sep, _) :: _ => if linearWhitespace sep then .linearWhitespace else .joined
    let word := receive ⟨ctx, before, after⟩ current
    let shown := displayGap previous gap word
    let later := match tail with
      | [] => []
      | (sep, next) :: more => go after word sep next more
    let output := word.display current :: later
    if shown.isEmpty then output else .source shown :: output

end Silmaril.Formats.Email.Mime.EncodedWord
