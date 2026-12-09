module

/-!
# A bounded WHATWG URL front end for non-special schemes

RASL parses its URLs "according to the URL Standard" (`whatwg-url` in `references.bib`), then
reads the host and the `application/x-www-form-urlencoded` query tuples. This module is the
general-URL half of that: a **bounded profile** of the WHATWG basic URL parser, given no base
URL and no state override, for **non-special** schemes. It is not a WHATWG URL parser.

What the profile computes, on a string of scalar values:

* **Preprocessing.** Leading and trailing C0 controls and spaces are removed, then every ASCII
  tab and newline (`preprocess`).
* **Scheme.** An ASCII letter, then ASCII alphanumerics, `+`, `-` and `.`, then `:`. The scheme
  is lowercased (`splitScheme`). With no scheme the input is a relative reference, and without a
  base URL that is a failure. Special schemes (`ftp`, `file`, `http`, `https`, `ws`, `wss`) use
  other host and path rules and are reported `unsupported`.
* **Fragment and query.** The first `#` starts the fragment and the first `?` before it starts
  the query. Neither can fail. The query is percent-encoded with the query percent-encode set
  (`queryEncode`). The fragment is kept raw.
* **Authority.** Only after `//`. It runs up to the first `/`. There is no `\` delimiter in
  non-special URLs. Userinfo is everything before the last `@`. It is kept raw and must not leave
  an empty host. The host ends at the first `:`, and the port is ASCII digits with value at most
  65535, or empty. An empty host before a `:` fails. The host is an **opaque host**: a forbidden
  host code point fails, and otherwise the host is percent-encoded with the C0 control
  percent-encode set (`opaqueHost`).
* **Path.** Kept as raw text (`Record.path`). WHATWG's segment list, dot-segment removal and
  path percent-encoding are not computed. RASL ignores paths.

**Unsupported, not failed.** A host that begins with `[` is an IPv6 literal. This profile does
not run the IPv6 parser, so it reports `unsupported (.ipv6Literal …)` and leaves open whether
WHATWG accepts it. Brackets anywhere else in the host or port always fail, in this profile and in
the standard alike. Userinfo, path and fragment are kept raw rather than percent-encoded.
Serialization is not modelled.

**Relation to the standard (argued, not proved).** No WHATWG URL model is formalized here.
Each `Failure` constructor names the validation error with which the basic URL parser returns
failure at the corresponding step, and on non-special inputs every other step of the standard
cannot fail. The per-step argument is in the docstrings and in `docs/rasl.md`. The
fixtures in `Silmaril.Formats.Rasl.Conformance` were cross-checked against an independent WHATWG
implementation (Node.js `URL`), but that is evidence, not a proof.
-/

@[expose] public section

namespace Silmaril.Formats.Rasl.Url

/-- The result of a bounded profile: a value, a failure the standard also reports, or an input
the profile does not decide. -/
inductive Outcome (F U α : Type) where
  | ok (value : α)
  | failure (reason : F)
  | unsupported (reason : U)
  deriving DecidableEq, Repr

/-- Map the value of an outcome. -/
def Outcome.map {F U α β : Type} (f : α → β) : Outcome F U α → Outcome F U β
  | .ok value => .ok (f value)
  | .failure reason => .failure reason
  | .unsupported reason => .unsupported reason

/-! ## Character classes -/

def isAsciiAlpha (c : Char) : Bool := ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')
def isAsciiDigit (c : Char) : Bool := '0' ≤ c && c ≤ '9'
def isAsciiHexDigit (c : Char) : Bool :=
  isAsciiDigit c || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')

/-- ASCII lowercase; every other character is unchanged. -/
def asciiLower (c : Char) : Char := if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

/-- A C0 control or space: U+0000 to U+0020. -/
def isC0ControlOrSpace (c : Char) : Bool := c.toNat ≤ 0x20

/-- An ASCII tab or newline: U+0009, U+000A, U+000D. -/
def isTabOrNewline (c : Char) : Bool := c == '\t' || c == '\n' || c == '\r'

/-- The characters after the first of a scheme: ASCII alphanumerics, `+`, `-`, `.`. -/
def isSchemeChar (c : Char) : Bool :=
  isAsciiAlpha c || isAsciiDigit c || c == '+' || c == '-' || c == '.'

/-- Forbidden host code points: NUL, tab, LF, CR, space, `#`, `/`, `:`, `<`, `>`, `?`, `@`,
`[`, `\`, `]`, `^`, `|`. -/
def isForbiddenHostCodePoint (c : Char) : Bool :=
  [(0 : Nat), 0x09, 0x0A, 0x0D, 0x20, 0x23, 0x2F, 0x3A, 0x3C, 0x3E, 0x3F, 0x40, 0x5B, 0x5C, 0x5D,
    0x5E, 0x7C].contains c.toNat

/-- The C0 control percent-encode set: C0 controls and every code point above U+007E. -/
def inC0ControlSet (c : Char) : Bool := c.toNat < 0x20 || 0x7E < c.toNat

/-- The query percent-encode set: the C0 control set, space, `"`, `#`, `<`, `>`. -/
def inQuerySet (c : Char) : Bool := inC0ControlSet c || [' ', '"', '#', '<', '>'].contains c

/-! ## Splitting -/

/-- Split at the first `c`: the part before it, and the part after it if there is one. -/
def splitFirst {α : Type} [BEq α] (c : α) : List α → List α × Option (List α)
  | [] => ([], none)
  | x :: xs =>
    if x == c then ([], some xs)
    else let (before, after) := splitFirst c xs; (x :: before, after)

/-- Split at the last `c`: the part before it if there is one, and the part after it. -/
def splitLast {α : Type} [BEq α] (c : α) (xs : List α) : Option (List α) × List α :=
  match splitFirst c xs.reverse with
  | (after, none) => (none, after.reverse)
  | (after, some before) => (some before.reverse, after.reverse)

/-! ## Preprocessing and scheme -/

/-- Remove leading and trailing C0 controls and spaces, then all ASCII tabs and newlines. -/
def preprocess (input : List Char) : List Char :=
  ((input.dropWhile isC0ControlOrSpace).reverse.dropWhile isC0ControlOrSpace).reverse.filter
    (fun c => !isTabOrNewline c)

/-- Scheme characters up to the first other character. -/
def takeScheme : List Char → List Char × List Char
  | [] => ([], [])
  | c :: rest =>
    if isSchemeChar c then let (name, after) := takeScheme rest; (c :: name, after)
    else ([], c :: rest)

/-- The scheme start and scheme states without a base URL: the lowercased scheme and the input
after its `:`, or `none` (no scheme; a failure without a base URL). -/
def splitScheme : List Char → Option (List Char × List Char)
  | c :: rest =>
    if isAsciiAlpha c then
      match takeScheme rest with
      | (name, ':' :: after) => some ((c :: name).map asciiLower, after)
      | _ => none
    else none
  | [] => none

/-- The special schemes, which this profile does not cover. -/
def specialSchemes : List (List Char) :=
  ["ftp".toList, "file".toList, "http".toList, "https".toList, "ws".toList, "wss".toList]

/-! ## Percent-encoding -/

def hexDigit (n : Nat) : Char := "0123456789ABCDEF".toList.getD n '0'

/-- Percent-encode a byte: `%` and two uppercase hex digits. -/
def percentEncodeByte (b : UInt8) : List Char :=
  ['%', hexDigit (b.toNat / 16), hexDigit (b.toNat % 16)]

/-- UTF-8 percent-encode every character in the set `inSet`. -/
def percentEncode (inSet : Char → Bool) : List Char → List Char
  | [] => []
  | c :: rest =>
    (if inSet c then (String.utf8EncodeChar c).flatMap percentEncodeByte else [c]) ++
      percentEncode inSet rest

/-- The query of a non-special URL, percent-encoded with the query percent-encode set. -/
def queryEncode (query : List Char) : List Char := percentEncode inQuerySet query

/-! ## Records -/

/-- The reasons this profile fails, each a failure of the basic URL parser. -/
inductive Failure where
  /-- No scheme, and no base URL (`missing-scheme-non-relative-URL`). -/
  | noScheme
  /-- Credentials or a port with no host (`host-missing`). -/
  | hostMissing
  /-- A forbidden host code point in an opaque host (`host-invalid-code-point`). -/
  | forbiddenHostCodePoint
  /-- A port with a non-digit or a value above 65535 (`port-invalid`, `port-out-of-range`). -/
  | invalidPort
  deriving DecidableEq, Repr

/-- Inputs the profile leaves undecided. -/
inductive Unsupported where
  /-- A special scheme (`ftp`, `file`, `http`, `https`, `ws`, `wss`). -/
  | specialScheme (scheme : List Char)
  /-- A host beginning with `[`: an IPv6 literal, not parsed here. -/
  | ipv6Literal (scheme : List Char) (hostAndPort : List Char)
  deriving DecidableEq, Repr

/-- An authority: raw userinfo (text before the last `@`), the opaque host after
percent-encoding, and the port. -/
structure Authority where
  userinfo : Option (List Char)
  host : List Char
  port : Option Nat
  deriving DecidableEq, Repr

/-- The parts of a non-special URL this profile keeps. `path` and `fragment` are raw text;
`query` is percent-encoded. -/
structure Record where
  scheme : List Char
  authority : Option Authority
  path : List Char
  query : Option (List Char)
  fragment : Option (List Char)
  deriving DecidableEq, Repr

abbrev Result (α : Type) := Outcome Failure Unsupported α

/-! ## Authority -/

/-- A port: empty, or ASCII digits with value at most 65535. -/
def parsePort (text : List Char) : Option (Option Nat) :=
  if text = [] then some none
  else if text.all isAsciiDigit then
    let value := text.foldl (fun n c => 10 * n + (c.toNat - '0'.toNat)) 0
    if value ≤ 65535 then some (some value) else none
  else none

/-- The opaque-host parser on a host that does not begin with `[`. -/
def opaqueHost (text : List Char) : Option (List Char) :=
  if text.any isForbiddenHostCodePoint then none else some (percentEncode inC0ControlSet text)

/-- The authority and host states of a non-special URL. -/
def parseAuthority (scheme text : List Char) : Result Authority :=
  let (userinfo, hostAndPort) := splitLast '@' text
  if userinfo.isSome && hostAndPort.isEmpty then .failure .hostMissing
  else if hostAndPort.head? == some '[' then .unsupported (.ipv6Literal scheme hostAndPort)
  else
    let (hostText, portText) := splitFirst ':' hostAndPort
    if portText.isSome && hostText.isEmpty then .failure .hostMissing
    else
      match opaqueHost hostText with
      | none => .failure .forbiddenHostCodePoint
      | some host =>
        match parsePort (portText.getD []) with
        | none => .failure .invalidPort
        | some port => .ok ⟨userinfo, host, port⟩

/-! ## The profile -/

/-- The input after `scheme:` of a non-special URL. -/
def parseNonSpecial (scheme rest : List Char) : Result Record :=
  let (beforeFragment, fragment) := splitFirst '#' rest
  let (beforeQuery, query) := splitFirst '?' beforeFragment
  let query := query.map queryEncode
  match beforeQuery with
  | '/' :: '/' :: afterSlashes =>
    let (authorityText, path) := splitFirst '/' afterSlashes
    let path := match path with
      | none => []
      | some tail => '/' :: tail
    match parseAuthority scheme authorityText with
    | .ok authority => .ok ⟨scheme, some authority, path, query, fragment⟩
    | .failure reason => .failure reason
    | .unsupported reason => .unsupported reason
  | path => .ok ⟨scheme, none, path, query, fragment⟩

/-- The bounded profile of the basic URL parser with no base URL. -/
def parse (input : List Char) : Result Record :=
  match splitScheme (preprocess input) with
  | none => .failure .noScheme
  | some (scheme, rest) =>
    if specialSchemes.contains scheme then .unsupported (.specialScheme scheme)
    else parseNonSpecial scheme rest

/-! ## `application/x-www-form-urlencoded` -/

def hexValue? (b : UInt8) : Option Nat :=
  if 0x30 ≤ b && b ≤ 0x39 then some (b.toNat - 0x30)
  else if 0x41 ≤ b && b ≤ 0x46 then some (b.toNat - 0x37)
  else if 0x61 ≤ b && b ≤ 0x66 then some (b.toNat - 0x57)
  else none

/-- Percent-decode bytes; a `%` not followed by two hex digits is kept. -/
def percentDecode : List UInt8 → List UInt8
  | [] => []
  | b :: rest =>
    if b == 0x25 then
      match _shape : rest with
      | h :: l :: tail =>
        match hexValue? h, hexValue? l with
        | some hi, some lo => (16 * hi + lo).toUInt8 :: percentDecode tail
        | _, _ => b :: percentDecode rest
      | _ => b :: percentDecode rest
    else b :: percentDecode rest
termination_by bytes => bytes.length
decreasing_by all_goals simp_all; try omega

/-- Split on every `c`: `n` occurrences give `n + 1` pieces. -/
def splitAll {α : Type} [BEq α] (c : α) : List α → List (List α)
  | [] => [[]]
  | x :: xs =>
    if x == c then [] :: splitAll c xs
    else match splitAll c xs with
      | [] => [[x]]
      | piece :: pieces => (x :: piece) :: pieces

/-- One name-value tuple, before UTF-8 decoding: split at the first `=`, `+` read as a space,
then percent-decoded. -/
def formTuple (sequence : List UInt8) : List UInt8 × List UInt8 :=
  let plus (bytes : List UInt8) := bytes.map (fun b => if b == 0x2B then 0x20 else b)
  let (name, value) := splitFirst 0x3D sequence
  (percentDecode (plus name), percentDecode (plus (value.getD [])))

/-- The `application/x-www-form-urlencoded` parser up to UTF-8 decoding (URL Standard §5.1):
split on `&`, drop empty sequences, then `formTuple`. A name or value whose bytes are not
UTF-8 becomes U+FFFD in the standard; callers decide what that means for them. -/
def formParse (bytes : List UInt8) : List (List UInt8 × List UInt8) :=
  ((splitAll 0x26 bytes).filter (fun s => !s.isEmpty)).map formTuple

/-- The bytes of an ASCII string (each character below U+0080 is one byte). -/
def asciiBytes (chars : List Char) : List UInt8 := chars.map (fun c => c.toNat.toUInt8)

end Silmaril.Formats.Rasl.Url
