module



/-!
# AT Protocol identifiers: lexical syntax

The identifier syntaxes of the AT Protocol (`atproto-nsid`, `atproto-record-key`, `atproto-tid`,
`atproto-did`, `atproto-handle`, `atproto-at-uri` in `references.bib`, pinned at
`bluesky-social/atproto-website@e0128e8f`): NSIDs, record keys, TIDs, DIDs, handles, the
`at-identifier` union, and the *restricted* (Lexicon `at-uri`) AT URI form
`"at://" AUTHORITY [ "/" COLLECTION [ "/" RKEY ] ]`.

**Scope: lexical validity only.** Every check here is a pure function of the string. Nothing
resolves a handle (DNS TXT, `/.well-known/atproto-did`), a DID (PLC directory, `did:web`), an
NSID authority, or a record. A syntactically valid DID may use an unsupported method, and a
syntactically valid handle may have a TLD that "must immediately fail any attempt at
registration, resolution, etc."; those static, non-network restrictions are separate,
explicitly named checks (`Did.blessedMethod`, `Handle.disallowedTld`), and nothing here says what
an identifier resolves to.

The checks follow the comprehensive rule lists of the pinned specs. Where a rule list and the
reference regex leave a choice, the interop vectors
(`bluesky-social/atproto-interop-tests@056e5741`, `syntax/*.txt`, CC0) decide; the regression
`tests/formats/AtprotoIdentifier.lean` runs every vector. The full (non-Lexicon) AT URI
syntax, with queries, fragments and percent-encoding, is out of scope, as are NSID globs.

Each validator also checks a whole-string character class that its per-segment rules already
imply. That redundancy states the ASCII subset directly and gives `Thms` a short proof that no
valid authority, NSID or record key contains `/`.
-/

@[expose] public section

namespace Silmaril.Formats.Atproto

/-! ## Character classes -/

def isLower (c : Char) : Bool := 'a' ≤ c && c ≤ 'z'
def isUpper (c : Char) : Bool := 'A' ≤ c && c ≤ 'Z'
def isDigit (c : Char) : Bool := '0' ≤ c && c ≤ '9'
def isAlpha (c : Char) : Bool := isLower c || isUpper c
def isAlnum (c : Char) : Bool := isAlpha c || isDigit c

/-- ASCII lowercase; every other character is unchanged. -/
def lowerChar (c : Char) : Char := if isUpper c then Char.ofNat (c.toNat + 32) else c

/-- Hostname characters: ASCII letters, digits, hyphen and period. -/
def isHostChar (c : Char) : Bool := isAlnum c || c == '-' || c == '.'

/-- One hostname label: 1 to 63 ASCII letters, digits or hyphens, not starting or ending with a
hyphen. -/
def label (s : List Char) : Bool :=
  decide (1 ≤ s.length) && decide (s.length ≤ 63) && s.all (fun c => isAlnum c || c == '-') &&
    s.head? != some '-' && s.getLast? != some '-'

/-- The first character is an ASCII letter. -/
def startsAlpha (s : List Char) : Bool := match s with
  | c :: _ => isAlpha c
  | [] => false

/-! ## Handles -/

/-- Handle syntax (`atproto-handle`, "Handle Identifier Syntax"): at most 253 ASCII characters,
at least two period-separated labels, and a last label (the TLD) not starting with a digit. -/
def Handle.valid (s : List Char) : Bool :=
  decide (s.length ≤ 253) && s.all isHostChar &&
    let labels := s.splitOn '.'
    decide (2 ≤ labels.length) && labels.all label && startsAlpha (labels.getLastD [])

/-- A syntactically valid handle. Handles are case-insensitive; `Handle.normalize` lowercases. -/
abbrev Handle := { s : String // Handle.valid s.toList = true }

/-! ## DIDs -/

/-- Characters of a DID identifier section. -/
def isDidChar (c : Char) : Bool := isAlnum c || c == '.' || c == '_' || c == ':' || c == '%' || c == '-'

/-- The method and identifier sections of `did:<method>:<identifier>`, before validation. -/
def Did.split? (s : List Char) : Option (List Char × List Char) :=
  match s with
  | 'd' :: 'i' :: 'd' :: ':' :: rest =>
    let method := rest.takeWhile isLower
    match rest.drop method.length with
    | ':' :: identifier => some (method, identifier)
    | _ => none
  | _ => none

/-- Generic DID syntax as used in atproto (`atproto-did`, "DID Identifier Syntax"): lowercase
`did:`, a nonempty lowercase method, `:`, then a nonempty identifier of `A-Za-z0-9._:%-` not
ending in `:` or `%`, at most 2048 characters in all. Query and fragment parts are not allowed.
Percent-encoding is not validated, as the spec permits. -/
def Did.valid (s : List Char) : Bool :=
  decide (s.length ≤ 2048) && s.all isDidChar &&
    match Did.split? s with
    | some (method, identifier) =>
      !method.isEmpty && !identifier.isEmpty && identifier.all isDidChar &&
        identifier.getLast? != some ':' && identifier.getLast? != some '%'
    | none => false

/-- A syntactically valid DID, of any method. DIDs are case-sensitive and never normalized. -/
abbrev Did := { s : String // Did.valid s.toList = true }

def Did.method (did : Did) : String := match Did.split? did.val.toList with
  | some (method, _) => String.ofList method
  | none => ""

def Did.identifier (did : Did) : String := match Did.split? did.val.toList with
  | some (_, identifier) => String.ofList identifier
  | none => ""

/-! ## `at-identifier` -/

/-- A handle or a DID. A DID always contains `:` and a handle never does, so the two cases never
overlap (`Thms`: `Handle.not_did`). -/
inductive AtIdentifier where
  | did (value : Did)
  | handle (value : Handle)
  deriving DecidableEq

def AtIdentifier.parse? (s : String) : Option AtIdentifier :=
  if h : Did.valid s.toList = true then some (.did ⟨s, h⟩)
  else if h : Handle.valid s.toList = true then some (.handle ⟨s, h⟩)
  else none

def AtIdentifier.render : AtIdentifier → String
  | .did value => value.val
  | .handle value => value.val

/-! ## NSIDs -/

/-- NSID name segment: 1 to 63 ASCII letters or digits, starting with a letter. -/
def Nsid.nameOk (s : List Char) : Bool :=
  decide (1 ≤ s.length) && decide (s.length ≤ 63) && s.all isAlnum && startsAlpha s

/-- NSID syntax (`atproto-nsid`, "NSID Syntax"): at most 317 ASCII characters and at least three
period-separated segments. The domain authority (all but the last segment) is at most 253
characters, is made of hostname labels, and its first segment starts with a letter; the name (the
last segment) is `Nsid.nameOk`. The 253-character authority limit is the spec's; one interop
vector exceeds it (`Conformance.nsidAuthorityOver253`). -/
def Nsid.valid (s : List Char) : Bool :=
  decide (s.length ≤ 317) && s.all isHostChar &&
    let segments := s.splitOn '.'
    let authority := segments.dropLast
    decide (3 ≤ segments.length) && authority.all label &&
      decide ((['.'].intercalate authority).length ≤ 253) &&
      startsAlpha (authority.headD []) && Nsid.nameOk (segments.getLastD [])

/-- A syntactically valid NSID. The domain authority is case-insensitive (`Nsid.normalize`); the
name is case-sensitive. -/
abbrev Nsid := { s : String // Nsid.valid s.toList = true }

/-- The domain-authority segments, in NSID order (`com.example.fooBar` ↦ `["com", "example"]`). -/
def Nsid.authority (nsid : Nsid) : List String :=
  (nsid.val.toList.splitOn '.').dropLast.map String.ofList

/-- The name segment (`com.example.fooBar` ↦ `fooBar`). -/
def Nsid.name (nsid : Nsid) : String := String.ofList ((nsid.val.toList.splitOn '.').getLastD [])

/-- The domain authority as a hostname, segments reversed (`com.example.fooBar` ↦ `example.com`).
This is only the spec's string correspondence; nothing here looks the hostname up. -/
def Nsid.authorityDomain (nsid : Nsid) : String := ".".intercalate nsid.authority.reverse

/-! ## Record keys and TIDs -/

def isRecordKeyChar (c : Char) : Bool :=
  isAlnum c || c == '.' || c == '-' || c == '_' || c == ':' || c == '~'

/-- Baseline record-key syntax (`atproto-record-key`, "Record Key Syntax"): 1 to 512 characters
of `A-Za-z0-9.-_:~`, other than `.` and `..`. A Lexicon's record-key *type* (`tid`, `nsid`,
`literal:<value>`, `any`) is a further, schema-level constraint. -/
def RecordKey.valid (s : List Char) : Bool :=
  decide (1 ≤ s.length) && decide (s.length ≤ 512) && s.all isRecordKeyChar &&
    s != ['.'] && s != ['.', '.']

/-- A syntactically valid record key. Record keys are case-sensitive and never normalized. -/
abbrev RecordKey := { s : String // RecordKey.valid s.toList = true }

/-- The base32-sortable alphabet of TIDs. -/
def tidChars : List Char := "234567abcdefghijklmnopqrstuvwxyz".toList

/-- TID syntax (`atproto-tid`): 13 characters of `tidChars`, the first one of the first sixteen,
so that the 64-bit value's high bit is zero. -/
def Tid.valid (s : List Char) : Bool :=
  decide (s.length = 13) && s.all (· ∈ tidChars) &&
    match s with
    | c :: _ => decide (c ∈ tidChars.take 16)
    | [] => false

abbrev Tid := { s : String // Tid.valid s.toList = true }

/-! ## Restricted AT URIs -/

/-- The path of a restricted AT URI: none, a collection, or a collection and a record key. -/
inductive AtUri.Path where
  | repo
  | collection (nsid : Nsid)
  | record (nsid : Nsid) (rkey : RecordKey)
  deriving DecidableEq

/-- A restricted (Lexicon `at-uri`) AT URI (`atproto-at-uri`, "Restricted AT URI Syntax"): an
authority and an optional collection and record key, with no query, fragment, trailing slash or
percent-encoding. It is not a strong reference: it names a record but not its contents. -/
structure AtUri where
  authority : AtIdentifier
  path : AtUri.Path
  deriving DecidableEq

def AtUri.Path.segments : AtUri.Path → List String
  | .repo => []
  | .collection nsid => [nsid.val]
  | .record nsid rkey => [nsid.val, rkey.val]

/-- The URI's characters after `at://`: its `/`-separated segments. -/
def AtUri.body (uri : AtUri) : List Char :=
  ['/'].intercalate ((uri.authority.render :: uri.path.segments).map String.toList)

def AtUri.render (uri : AtUri) : String := String.ofList ("at://".toList ++ uri.body)

def AtUri.Path.parse? : List (List Char) → Option AtUri.Path
  | [] => some .repo
  | [nsid] =>
    if h : Nsid.valid nsid = true then
      some (.collection ⟨String.ofList nsid, by simpa using h⟩)
    else none
  | [nsid, rkey] =>
    if h : Nsid.valid nsid = true then
      if k : RecordKey.valid rkey = true then
        some (.record ⟨String.ofList nsid, by simpa using h⟩ ⟨String.ofList rkey, by simpa using k⟩)
      else none
    else none
  | _ => none

/-- Parse the restricted syntax. The scheme is lowercase `at`; segments are split at every `/`,
so an empty segment (a trailing or doubled slash) fails its component's check. -/
def AtUri.parse? (s : String) : Option AtUri :=
  match s.toList with
  | 'a' :: 't' :: ':' :: '/' :: '/' :: body =>
    match body.splitOn '/' with
    | authority :: path => do
      some ⟨← AtIdentifier.parse? (String.ofList authority), ← AtUri.Path.parse? path⟩
    | [] => none
  | _ => none

def AtUri.valid (s : String) : Bool := (AtUri.parse? s).isSome

/-! ## Normalization

Normalization lowercases the case-insensitive parts: a handle, and an NSID's domain authority. It
keeps DIDs, NSID names and record keys exactly. Validators accept unnormalized input, as the
reference implementations do; `AtUri.normalized` is a separate check for contexts (such as records)
that compare identifiers by string equality. -/

def Handle.normalizeChars (s : List Char) : List Char := s.map lowerChar

def Nsid.normalizeChars (s : List Char) : List Char :=
  let segments := s.splitOn '.'
  ['.'].intercalate ((segments.dropLast.map (List.map lowerChar)) ++ [segments.getLastD []])

/-- Whether the URI's handle (if any) and collection authority (if any) are lowercase. -/
def AtUri.normalized (uri : AtUri) : Bool :=
  (match uri.authority with
    | .handle h => Handle.normalizeChars h.val.toList == h.val.toList
    | .did _ => true) &&
  (match uri.path with
    | .repo => true
    | .collection c | .record c _ => Nsid.normalizeChars c.val.toList == c.val.toList)

/-! ## Static policy outside lexical validity

The specs list a few restrictions that are neither syntax nor network resolution. They are kept
apart so that a caller states which one it applies. -/

/-- atproto's "blessed" DID methods, `plc` and `web` (`atproto-did`, "Blessed DID Methods").
Other methods are valid syntax that "will not resolve or function properly". This does not
check method-specific syntax (such as `did:web`'s hostname-only rule). -/
def Did.blessedMethod (did : Did) : Bool := did.method == "plc" || did.method == "web"

/-- TLDs a handle may have syntactically but which "must immediately fail any attempt at
registration, resolution, etc." (`atproto-handle`, "Additional Non-Syntax Restrictions"). -/
def disallowedTlds : List String := ["alt", "arpa", "example", "internal", "invalid", "local", "localhost", "onion"]

def Handle.tld (handle : Handle) : String :=
  String.ofList (Handle.normalizeChars ((handle.val.toList.splitOn '.').getLastD []))

def Handle.disallowedTld (handle : Handle) : Bool := handle.tld ∈ disallowedTlds

/-- The special value `handle.invalid`: valid syntax, used to mark an account whose handle
does not verify, and "should not be accepted as a valid handle in most contexts". -/
def Handle.isInvalidMarker (handle : Handle) : Bool :=
  Handle.normalizeChars handle.val.toList == "handle.invalid".toList

end Silmaril.Formats.Atproto
