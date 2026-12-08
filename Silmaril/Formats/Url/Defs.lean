module

public import Silmaril.Formats.Parser.Defs

/-!
# WHATWG URL records and the executable basic URL parser

This topic owns the format-independent URL contract.  It follows the state machine in the
pinned WHATWG URL Standard rather than an RFC 3986 grammar.  The parser is intentionally
three-valued: `failure` is a standard parse failure, while `unsupported` identifies a
standard branch whose data tables are not yet present in this topic.  This keeps callers from
mistaking a tooling/data gap for a validation error.

The first executable slice covers preprocessing, absolute and relative references, special,
file, non-special and opaque paths, authority credentials and ports, query/fragment splitting,
and the standard percent-encode sets.  Host parsing records IPv4 and bracketed IPv6 spelling,
with IPv6 validation and the UTS #46/IDNA boundary explicit in `Unsupported`.  The remaining
state transitions and WPT fixture inventory are tracked in `docs/projects/url-standard.md`.

No ambient browser, DNS, network, or platform URL implementation is consulted.
-/

@[expose] public section

namespace Silmaril.Formats.Url

inductive Outcome (F U α : Type) where
  | ok (value : α)
  | failure (reason : F)
  | unsupported (reason : U)
  deriving DecidableEq, Repr

def Outcome.map {F U α β : Type} (f : α → β) : Outcome F U α → Outcome F U β
  | .ok value => .ok (f value)
  | .failure reason => .failure reason
  | .unsupported reason => .unsupported reason

def Outcome.isOk {F U α : Type} : Outcome F U α → Bool
  | .ok _ => true
  | _ => false

def Outcome.isFailure {F U α : Type} : Outcome F U α → Bool
  | .failure _ => true
  | _ => false

inductive Host where
  | empty
  | domain (labels : List (List Char))
  | ipv4 (octets : List UInt8)
  | ipv6 (spelling : List Char)
  | opaque (value : List Char)
  deriving DecidableEq, Repr

inductive Path where
  | hierarchical (absolute : Bool) (segments : List (List Char))
  | opaque (value : List Char)
  deriving DecidableEq, Repr

structure Authority where
  username : List Char
  password : Option (List Char)
  host : Host
  port : Option Nat
  deriving DecidableEq, Repr

structure Record where
  scheme : List Char
  authority : Option Authority
  path : Path
  query : Option (List Char)
  fragment : Option (List Char)
  deriving DecidableEq, Repr

inductive Failure where
  | missingScheme
  | invalidScheme
  | hostMissing
  | forbiddenHostCodePoint
  | invalidPort
  | portOutOfRange
  | invalidIpv4
  | invalidIpv6
  | invalidUtf8
  deriving DecidableEq, Repr

inductive Unsupported where
  | specialScheme (scheme : List Char)
  | idna (host : List Char)
  | ipv6 (host : List Char)
  | unicodeHost (host : List Char)
  deriving DecidableEq, Repr

abbrev Result (α : Type) := Outcome Failure Unsupported α

/-! ## State inventory -/

inductive State where
  | schemeStart | scheme | noScheme | specialRelativeOrAuthority
  | pathOrAuthority | relative | relativeSlash | specialRelativeSlash
  | specialAuthoritySlashes | specialAuthorityIgnoreSlashes | authority
  | host | hostname | port | file | fileSlash | fileHost | pathStart
  | path | opaquePath | query | fragment
  deriving DecidableEq, Repr

def allStates : List State :=
  [.schemeStart, .scheme, .noScheme, .specialRelativeOrAuthority, .pathOrAuthority,
   .relative, .relativeSlash, .specialRelativeSlash, .specialAuthoritySlashes,
   .specialAuthorityIgnoreSlashes, .authority, .host, .hostname, .port, .file, .fileSlash,
   .fileHost, .pathStart, .path, .opaquePath, .query, .fragment]

def isAsciiAlpha (c : Char) : Bool := ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')
def isAsciiDigit (c : Char) : Bool := '0' ≤ c && c ≤ '9'
def isAsciiHexDigit (c : Char) : Bool :=
  isAsciiDigit c || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')
def asciiLower (c : Char) : Char :=
  if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c
def isC0ControlOrSpace (c : Char) : Bool := c.toNat ≤ 0x20
def isTabOrNewline (c : Char) : Bool := c == '\t' || c == '\n' || c == '\r'
def isSchemeChar (c : Char) : Bool := isAsciiAlpha c || isAsciiDigit c || c == '+' || c == '-' || c == '.'
def isSpecial (scheme : List Char) : Bool :=
  ["ftp".toList, "file".toList, "http".toList, "https".toList, "ws".toList, "wss".toList].contains scheme
def isForbiddenHostCodePoint (c : Char) : Bool :=
  [0, 0x09, 0x0A, 0x0D, 0x20, 0x23, 0x2F, 0x3A, 0x3C, 0x3E, 0x3F, 0x40, 0x5B, 0x5C, 0x5D,
    0x5E, 0x7C].contains c.toNat
def inC0ControlSet (c : Char) : Bool := c.toNat < 0x20 || 0x7E < c.toNat
def inQuerySet (c : Char) : Bool := inC0ControlSet c || [' ', '"', '#', '<', '>'].contains c
def inPathSet (c : Char) : Bool := inQuerySet c || ['?', '`', '{', '}'].contains c

def preprocess (input : List Char) : List Char :=
  ((input.dropWhile isC0ControlOrSpace).reverse.dropWhile isC0ControlOrSpace).reverse.filter
    (fun c => !isTabOrNewline c)

def splitFirst {α : Type} [BEq α] (c : α) : List α → List α × Option (List α)
  | [] => ([], none)
  | x :: xs => if x == c then ([], some xs)
    else let (before, after) := splitFirst c xs; (x :: before, after)

def splitLast {α : Type} [BEq α] (c : α) (xs : List α) : Option (List α) × List α :=
  match splitFirst c xs.reverse with
  | (after, none) => (none, after.reverse)
  | (after, some before) => (some before.reverse, after.reverse)

def takeScheme : List Char → List Char × List Char
  | [] => ([], [])
  | c :: rest => if isSchemeChar c then let (name, after) := takeScheme rest; (c :: name, after)
    else ([], c :: rest)

def splitScheme : List Char → Option (List Char × List Char)
  | c :: rest => if isAsciiAlpha c then
      match takeScheme rest with
      | (name, ':' :: after) => some ((c :: name).map asciiLower, after)
      | _ => none
    else none
  | [] => none

def hexDigit (n : Nat) : Char := "0123456789ABCDEF".toList.getD n '0'
def percentEncodeByte (b : UInt8) : List Char := ['%', hexDigit (b.toNat / 16), hexDigit (b.toNat % 16)]
def percentEncode (inSet : Char → Bool) : List Char → List Char
  | [] => []
  | c :: rest =>
    (if inSet c then (String.utf8EncodeChar c).flatMap percentEncodeByte else [c]) ++
      percentEncode inSet rest

def parsePort (text : List Char) : Option (Option Nat) :=
  if text = [] then some none
  else if text.all isAsciiDigit then
    let value := text.foldl (fun n c => 10 * n + (c.toNat - '0'.toNat)) 0
    if value ≤ 65535 then some (some value) else none
  else none

def parseIpv4 (text : List Char) : Option (List UInt8) :=
  let pieces := text.splitOn '.'
  if pieces.length != 4 || pieces.any (fun p => p.isEmpty || !p.all isAsciiDigit) then none
  else
    let values := pieces.map (fun p => p.foldl (fun n c => 10 * n + (c.toNat - '0'.toNat)) 0)
    if values.any (· > 255) then none else some (values.map UInt8.ofNat)

def parseHost (scheme text : List Char) : Result Host :=
  if text = [] then
    if scheme = "file".toList then .ok .empty else .failure .hostMissing
  else if text.head? == some '[' then
    if text.getLast? == some ']' then .unsupported (.ipv6 text)
    else .failure .invalidIpv6
  else if text.any (fun c => c.toNat > 0x7F) then .unsupported (.unicodeHost text)
  else if text.any isForbiddenHostCodePoint then .failure .forbiddenHostCodePoint
  else if !isSpecial scheme then .ok (.opaque (percentEncode inC0ControlSet text))
  else match parseIpv4 text with
    | some octets => .ok (.ipv4 octets)
    | none =>
      if text.any (· == '%') || text.any (· == '^') then .failure .forbiddenHostCodePoint
      else .ok (.domain ((text.map asciiLower).splitOn '.'))

def parseAuthority (scheme text : List Char) : Result (List Char × Option (List Char) × Host × Option Nat) :=
  let (userinfo, hostAndPort) := splitLast '@' text
  let (username, password) := match userinfo with
    | none => ([], none)
    | some value => let (u, p) := splitFirst ':' value; (u, p)
  let (hostText, portText) := if hostAndPort.head? == some '[' then
      match hostAndPort.drop 1 |>.findIdx? (· == ']') with
      | some i => (hostAndPort.take (i + 2), (hostAndPort.drop (i + 2)).dropWhile (· == ':'))
      | none => (hostAndPort, none)
    else splitFirst ':' hostAndPort
  if hostText = [] && (userinfo.isSome || portText.isSome) then .failure .hostMissing
  else match parseHost scheme hostText with
    | .ok host => match parsePort (portText.getD []) with
      | some port => .ok (username, password, host, port)
      | none => if (portText.getD []).all isAsciiDigit then .failure .portOutOfRange else .failure .invalidPort
    | .failure reason => .failure reason
    | .unsupported reason => .unsupported reason

def pathSegments (absolute : Bool) (text : List Char) : Path :=
  .hierarchical absolute ((text.splitOn '/').map (percentEncode inPathSet))

def splitComponents (rest : List Char) : List Char × Option (List Char) × Option (List Char) :=
  let (beforeFragment, fragment) := splitFirst '#' rest
  let (beforeQuery, query) := splitFirst '?' beforeFragment
  (beforeQuery, query.map (percentEncode inQuerySet), fragment)

def parseAbsolute (scheme rest : List Char) : Result Record :=
  let (beforeQuery, query, fragment) := splitComponents rest
  let hasAuthority := beforeQuery.take 2 == ['/', '/'] ||
    (isSpecial scheme && beforeQuery.take 2 == ['\\', '\\'])
  if hasAuthority then
    let after := beforeQuery.drop 2
    let (authorityText, pathText) := match after.findIdx? (fun c => c == '/' || (isSpecial scheme && c == '\\')) with
      | none => (after, [])
      | some i => (after.take i, after.drop i)
    match parseAuthority scheme authorityText with
    | .ok (username, password, host, port) =>
      let path := if scheme = "file".toList then pathSegments true (pathText.map (fun c => if c == '\\' then '/' else c))
        else pathSegments true pathText
      .ok ⟨scheme, some ⟨username, password, host, port⟩, path, query, fragment⟩
    | .failure reason => .failure reason
    | .unsupported reason => .unsupported reason
  else if isSpecial scheme then
    .failure .hostMissing
  else
    .ok ⟨scheme, none, .opaque (percentEncode inPathSet beforeQuery), query, fragment⟩

def joinPathPrefix : List (List Char) → List Char
  | [] => []
  | segment :: rest => segment ++ ['/'] ++ joinPathPrefix rest

def mergeRelative (base : Record) (input : List Char) : Result Record :=
  let (beforeQuery, query, fragment) := splitComponents input
  if beforeQuery = [] then .ok { base with query := query, fragment := fragment }
  else if beforeQuery.head? == some '/' then
    .ok { base with path := pathSegments true beforeQuery, query := query, fragment := fragment }
  else
    match base.path with
    | .hierarchical absolute segments =>
      let merged := joinPathPrefix segments.dropLast ++ beforeQuery
      .ok { base with path := pathSegments absolute merged, query := query, fragment := fragment }
    | .opaque _ => .failure .missingScheme

def parseWithBase (base : Option Record) (input : List Char) : Result Record :=
  let clean := preprocess input
  match splitScheme clean with
  | some (scheme, rest) => if isSpecial scheme then parseAbsolute scheme rest else parseAbsolute scheme rest
  | none => match base with
    | none => .failure .missingScheme
    | some value => if clean.take 2 == ['/', '/'] then parseAbsolute value.scheme ("//".toList ++ clean.drop 2)
      else mergeRelative value clean

def parse (input : List Char) : Result Record := parseWithBase none input

def authorityHost (record : Record) : Option Host := record.authority.map Authority.host

def authorityQuery (record : Record) : Option (List Char) := record.query

def parseBytes (bytes : List UInt8) : Result Record :=
  match String.fromUTF8? bytes.toByteArray with
  | some text => parse text.toList
  | none => .failure .invalidUtf8

def parse? (bytes : List UInt8) : Option Record :=
  match parseBytes bytes with
  | .ok record => some record
  | _ => none

def parseBytesRel : Silmaril.Formats.Parser.ParseRel Record :=
  Silmaril.Formats.Parser.partialParser parse?

def serializeHost : Host → List Char
  | .empty => []
  | .domain labels => String.intercalate "." (labels.map String.ofList) |>.toList
  | .ipv4 octets => String.intercalate "." (octets.map (fun n => toString n.toNat)) |>.toList
  | .ipv6 spelling => '[' :: spelling ++ [']']
  | .opaque value => value

def serializePath : Path → List Char
  | .hierarchical absolute segments => (if absolute then ['/'] else []) ++ (String.intercalate "/" (segments.map String.ofList)).toList
  | .opaque value => value

def serialize (record : Record) : List Char :=
  let authority := match record.authority with
    | none => []
    | some value => "//".toList ++ value.username ++
      (match value.password with | none => [] | some p => ':' :: p) ++ ['@'] ++
      serializeHost value.host ++
      (match value.port with | none => [] | some p => ':' :: (toString p).toList)
  record.scheme ++ [':'] ++ authority ++ serializePath record.path ++
    (match record.query with | none => [] | some q => '?' :: q) ++
    (match record.fragment with | none => [] | some f => '#' :: f)

end Silmaril.Formats.Url

end
