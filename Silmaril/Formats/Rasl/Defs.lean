module

public import Silmaril.Formats.Cbor.Drisl.Cid.Defs
public import Silmaril.Formats.Rasl.Host.Defs
public import Silmaril.Formats.Parser.Defs

/-!
# RASL URLs: the `rasl` scheme, its parse algorithm and its meaning

RASL (`dasl-rasl` in `references.bib`: *RASL — Retrieval of Arbitrary Structures & Links*,
last updated 2026-02-23, status Stabilising) defines one URL scheme, `rasl`. Its authority is a
DASL CID (`dasl-cid`), and its query holds zero or more `hint` entries, hosts that may serve that
CID. The modules are layered as the specification is:

1. **General URL syntax** is `Silmaril.Formats.Rasl.Url`, a bounded WHATWG profile for
   non-special schemes. It knows nothing about RASL.
2. **Registration and dispatch** happen here. RASL registers exactly one scheme, `rasl`
   (`registeredSchemes`). WHATWG scheme names are case-insensitive, so `RASL:` dispatches too.
   Any other scheme is `unsupported (.scheme …)`.

   *An explicit choice:* the spec's parse steps never compare the scheme, but they introduce the
   `rasl` scheme as "the entry point into RASL semantics". No other scheme is interpreted here.
3. **RASL interpretation** (`interpret`) follows "parse a RASL URL" step by step:

   * a WHATWG failure is a failure;
   * the host must be a valid DASL CID string. This is the existing `Cid .dasl` with its
     canonical `CidCodec.read?`: `b` followed by lowercase unpadded base32. The host of a
     non-special URL is opaque, and WHATWG neither lowercases nor percent-decodes it. So
     `rasl://BAFK…` and `rasl://%62afk…` fail. A missing host (`rasl:bafk…`, `rasl:/bafk…`)
     fails, and so does an IPv6 literal, whichever way WHATWG parses it, since no CID string
     begins with `[`;
   * the query tuples whose decoded name is exactly `hint` are collected, and each value is kept
     only if `Host.verdict` says it is a valid `https` host string;
   * the result carries the URL's parts, the CID and the hints.

   A hint value whose bytes are not UTF-8 decodes to U+FFFD and is invalid. A non-ASCII value
   needs IDNA and makes the whole result `unsupported (.hint …)`, as does an undecided ASCII
   value. The result is never a guess.
4. **Meaning** (`Parsed.meaning`) is the CID and the hint list. The path ("expected to be
   ignored"; "implementations should ignore paths"), userinfo, port and fragment are kept in the
   record and carry no meaning (`Thms`: `interpretRecord_meaning_congr`).

**Canonical wire form.** `RaslUrl.render` prints `rasl://<cid>/`, followed by
`?hint=<h>&hint=<h>…` when there are hints. Every hint is validated, so this is the spec's own
example shape. `Thms` proves that the parse of the rendering means the URL rendered
(`parse_render`). Many strings share one meaning: case in the scheme, the path, the fragment,
userinfo, a port, invalid hints and percent-encoded names all leave it unchanged. RASL defines
no byte ranges, relative form or other schemes, so none are modelled.

Retrieval is in `Silmaril.Formats.Rasl.Fetch`.
-/

@[expose] public section

namespace Silmaril.Formats.Rasl

open Silmaril.Formats.Cbor.Drisl
open Silmaril.Formats.Rasl.Url (Outcome)

/-! ## Scheme registration -/

/-- The schemes RASL defines, in WHATWG's lowercased form: only `rasl`. -/
def registeredSchemes : List (List Char) := ["rasl".toList]

/-! ## The abstract syntax -/

/-- A hint: an ASCII string that `Host.verdict` accepts as a valid `https` host string. -/
abbrev Hint := { text : List Char // Host.verdict text = .valid }

/-- The meaning of a RASL URL: a DASL CID and location hints, in order. -/
structure RaslUrl where
  cid : Cid .dasl
  hints : List Hint
  deriving DecidableEq

/-- The result of "parse a RASL URL": the URL's parts, the CID and the hints. -/
structure Parsed where
  record : Url.Record
  cid : Cid .dasl
  hints : List Hint
  deriving DecidableEq

/-- The CID and hints of a parsed RASL URL. -/
def Parsed.meaning (parsed : Parsed) : RaslUrl := ⟨parsed.cid, parsed.hints⟩

/-! ## Parsing -/

/-- Why parsing a RASL URL fails. -/
inductive Failure where
  /-- The URL Standard returns failure. -/
  | url (reason : Url.Failure)
  /-- The URL has no host (no `//` authority). -/
  | noHost
  /-- The host is not a valid DASL CID string. -/
  | hostNotCid
  deriving DecidableEq, Repr

/-- Inputs outside RASL or outside the profile. -/
inductive Unsupported where
  /-- A scheme RASL does not register. -/
  | scheme (name : List Char)
  /-- A `hint` value whose validity the profile does not decide (decoded bytes). -/
  | hint (value : List UInt8) (reason : Host.Unsupported)
  deriving DecidableEq, Repr

abbrev Result (α : Type) := Outcome Failure Unsupported α

/-- The characters of ASCII bytes. -/
def asciiChars (bytes : List UInt8) : List Char := bytes.map (fun b => Char.ofNat b.toNat)

/-- Keep the valid `hint` values (decoded bytes), in order. An ASCII value is judged by
`Host.verdict`. A non-ASCII value that is UTF-8 needs IDNA and is undecided. Bytes that are not
UTF-8 decode to U+FFFD, which no valid host string contains. Any undecided value makes the result
unsupported. -/
def collectHints : List (List UInt8) → Result (List Hint)
  | [] => .ok []
  | value :: rest =>
    if value.all (· < 0x80) then
      match valid : Host.verdict (asciiChars value) with
      | .valid => (collectHints rest).map (⟨_, valid⟩ :: ·)
      | .invalid => collectHints rest
      | .unsupported reason => .unsupported (.hint value reason)
    else if (String.fromUTF8? ⟨value.toArray⟩).isSome then .unsupported (.hint value .nonAscii)
    else collectHints rest

/-- The decoded values of the query tuples named exactly `hint`. -/
def hintValues (query : Option (List Char)) : List (List UInt8) :=
  ((Url.formParse (Url.asciiBytes (query.getD []))).filter (·.1 == Url.asciiBytes "hint".toList)).map
    (·.2)

/-- Steps 3 to 6 of "parse a RASL URL", on the parts of a non-special URL. -/
def interpretRecord (record : Url.Record) : Result Parsed :=
  match record.authority with
  | none => .failure .noHost
  | some authority =>
    match (Cid.codec .dasl).read? (String.ofList authority.host) with
    | none => .failure .hostNotCid
    | some cid => (collectHints (hintValues record.query)).map (⟨record, cid, ·⟩)

/-- Steps 2 to 6 on the outcome of the URL profile. An IPv6 literal fails whatever WHATWG makes
of it: if parsed, it is an IPv6 address, not a CID string. -/
def interpret : Url.Result Url.Record → Result Parsed
  | .ok record => interpretRecord record
  | .failure reason => .failure (.url reason)
  | .unsupported (.ipv6Literal _ _) => .failure .hostNotCid
  | .unsupported (.specialScheme name) => .unsupported (.scheme name)

/-- **Parse a RASL URL**: the URL profile's scheme dispatches, then `interpret`. -/
def parse (input : String) : Result Parsed :=
  match Url.splitScheme (Url.preprocess input.toList) with
  | none => .failure (.url .noScheme)
  | some (scheme, rest) =>
    if registeredSchemes.contains scheme then interpret (Url.parseNonSpecial scheme rest)
    else .unsupported (.scheme scheme)

/-- The parse as a relation from UTF-8 bytes (`Formats.Parser.ParseRel`): bytes that decode to a
string RASL parses successfully. -/
def parseRel : Formats.Parser.ParseRel Parsed :=
  Formats.Parser.partialParser fun bytes =>
    match String.fromUTF8? ⟨bytes.toArray⟩ with
    | some input =>
      match parse input with
      | .ok parsed => some parsed
      | _ => none
    | none => none

/-! ## The canonical wire form -/

/-- `hint=<h>` entries separated by `&`. -/
def renderHints : List Hint → List Char
  | [] => []
  | [hint] => "hint=".toList ++ hint.val
  | hint :: rest => "hint=".toList ++ hint.val ++ '&' :: renderHints rest

/-- The canonical RASL URL characters. -/
def RaslUrl.renderChars (url : RaslUrl) : List Char :=
  "rasl://".toList ++ ((Cid.codec .dasl).render url.cid).toList ++ ['/'] ++
    match url.hints with
    | [] => []
    | hints => '?' :: renderHints hints

/-- The canonical RASL URL: `rasl://<cid>/`, then `?hint=…&hint=…` if there are hints. -/
def RaslUrl.render (url : RaslUrl) : String := String.ofList url.renderChars

end Silmaril.Formats.Rasl
