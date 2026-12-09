module

public import Lean.Data.Json
public import Silmaril.Formats.JsonPointer.Utf8
public import Silmaril.Formats.JsonPointer.OrderedJson

/-!
# RFC 6901 JSON Pointer core definitions

Implements RFC 6901 ("JavaScript Object Notation (JSON) Pointer"):
* **§3 Syntax**: `JsonPointer`, strict `parse` (`~0` → `~`, `~1` → `/`, rejecting all
  other `~` escapes and non-empty strings without a leading `/`), and canonical `render`.
* **§4 Evaluation**: typed `JsonPointerView` observation class exposing exact container
  kind (`ValueView`), object member lists (with `ObjectLookup` distinguishing `.unique`,
  `.duplicate`, and `.missing` under exact character-by-character Unicode comparison
  without normalization), and array lookup with strict non-leading-zero `array-index`
  parsing and explicit `"-"` (`afterLast`) handling.
* **§5 JSON String Representation**: layered `parseJsonStringLiteral` / `toJsonStringLiteral`
  that decodes/encodes the RFC 8259 JSON string layer separately from the RFC 6901 pointer layer.
* **§6 URI Fragment Identifier Representation**: strict `parseUriFragment` / `toUriFragment`
  enforcing the leading `#`, RFC 3986 fragment character set, strict `%XX` percent-encoding,
  and strict RFC 3629 UTF-8 decoding.
* **Raw bytes and JSON document byte APIs**: `parseBytes` / `toBytes`, fragment/JSON-string
  byte APIs, and end-to-end document byte resolvers for both `Lean.Json` and the
  duplicate-preserving `OrderedJson` representation.

Note on `Lean.Json`: `Lean.Json.obj` stores members in a `Std.TreeMap.Raw`, which deduplicates
object keys when parsing JSON text. Use `OrderedJson` (or any custom `JsonPointerView` whose
`ValueView.object` preserves duplicate members) when RFC 6901 §4 duplicate-member rejection
must be observed from raw JSON documents.
-/

@[expose] public section

namespace Silmaril.Formats.JsonPointer

universe u

/-! ## Core pointer type -/

/-- A parsed RFC 6901 JSON Pointer: a sequence of decoded reference tokens.
An empty token list `[]` represents the root document (`""`). -/
structure JsonPointer where
  tokens : List String
  deriving DecidableEq, BEq, Repr, Inhabited

namespace JsonPointer

/-- The root JSON Pointer (`""`), targeting the whole document. -/
def root : JsonPointer := ⟨[]⟩

/-- Construct a JSON Pointer from decoded reference tokens. -/
def ofTokens (tokens : List String) : JsonPointer := ⟨tokens⟩

/-- True iff this pointer targets the root document. -/
def isEmpty (p : JsonPointer) : Bool := p.tokens.isEmpty

/-- Number of reference tokens in this pointer. -/
def length (p : JsonPointer) : Nat := p.tokens.length

/-- Append one decoded reference token to the end of a pointer. -/
def push (p : JsonPointer) (token : String) : JsonPointer :=
  ⟨p.tokens ++ [token]⟩

/-- Concatenate two JSON Pointers. -/
def append (p q : JsonPointer) : JsonPointer :=
  ⟨p.tokens ++ q.tokens⟩

/-- Return the parent pointer, or `none` if already at the root. -/
def parent? (p : JsonPointer) : Option JsonPointer :=
  match p.tokens.reverse with
  | [] => none
  | _ :: revInit => some ⟨revInit.reverse⟩

/-- Return the final reference token, or `none` if at the root. -/
def last? (p : JsonPointer) : Option String :=
  p.tokens.getLast?

end JsonPointer

/-! ## §3 Plain RFC 6901 syntax: errors, parser, renderer -/

/-- Errors when parsing a plain RFC 6901 JSON Pointer string (§3). -/
inductive ParseError where
  /-- Non-empty JSON Pointer does not begin with `'/'`. -/
  | missingLeadingSlash (firstChar : Char)
  /-- Trailing `'~'` at the end of a reference token or pointer. -/
  | danglingTilde (offset : Nat)
  /-- `'~'` followed by a character other than `'0'` or `'1'`. -/
  | invalidEscape (offset : Nat) (char : Char)
  deriving DecidableEq, BEq, Repr

/-- Escape characters of a single decoded reference token per RFC 6901 §3 (`~` → `~0`, `/` → `~1`). -/
def escapeTokenChars (token : String) : List Char :=
  token.toList.flatMap fun c =>
    if c == '~' then ['~', '0']
    else if c == '/' then ['~', '1']
    else [c]

/-- Escape a single decoded reference token per RFC 6901 §3 (`~` → `~0`, `/` → `~1`). -/
def escapeToken (token : String) : String :=
  String.ofList (escapeTokenChars token)

/-- Unescape characters of a single reference token (stopping before `'/'` is handled by
the pointer splitter). Strictly accepts only `~0` and `~1`. -/
def unescapeChars (offset : Nat) (acc : List Char) :
    List Char → Except ParseError (List Char)
  | [] => .ok acc.reverse
  | '~' :: [] => .error (.danglingTilde offset)
  | '~' :: '0' :: rest => unescapeChars (offset + 2) ('~' :: acc) rest
  | '~' :: '1' :: rest => unescapeChars (offset + 2) ('/' :: acc) rest
  | '~' :: c :: _ => .error (.invalidEscape (offset + 1) c)
  | c :: rest => unescapeChars (offset + 1) (c :: acc) rest

/-- Strictly unescape a single reference token per RFC 6901 §3–§4. -/
def unescapeToken (rawToken : String) : Except ParseError String :=
  String.ofList <$> unescapeChars 0 [] rawToken.toList

/-- Parse reference tokens after the initial `'/'` of a non-empty JSON Pointer. -/
def parseTokensAux (offset : Nat) (curTok : List Char) (accToks : List String) :
    List Char → Except ParseError (List String)
  | [] => .ok (String.ofList curTok.reverse :: accToks).reverse
  | '/' :: rest =>
    parseTokensAux (offset + 1) [] (String.ofList curTok.reverse :: accToks) rest
  | '~' :: [] => .error (.danglingTilde offset)
  | '~' :: '0' :: rest => parseTokensAux (offset + 2) ('~' :: curTok) accToks rest
  | '~' :: '1' :: rest => parseTokensAux (offset + 2) ('/' :: curTok) accToks rest
  | '~' :: c :: _ => .error (.invalidEscape (offset + 1) c)
  | c :: rest => parseTokensAux (offset + 1) (c :: curTok) accToks rest

/-- Parse a plain RFC 6901 JSON Pointer string (§3).
* `""` parses to `JsonPointer.root` (`tokens = []`).
* `"/"` parses to `⟨[""]⟩` (one empty member name).
* Non-empty inputs not starting with `'/'` fail with `.missingLeadingSlash`.
* Only `~0` (`'~'`) and `~1` (`'/'`) escapes are accepted. -/
def parse (input : String) : Except ParseError JsonPointer :=
  match input.toList with
  | [] => .ok JsonPointer.root
  | '/' :: rest => JsonPointer.ofTokens <$> parseTokensAux 1 [] [] rest
  | c :: _ => .error (.missingLeadingSlash c)

/-- Render a `JsonPointer` to its canonical plain RFC 6901 string (§3). -/
def render (ptr : JsonPointer) : String :=
  String.ofList <| ptr.tokens.flatMap fun tok => '/' :: escapeTokenChars tok

instance : ToString JsonPointer where
  toString := render

/-! ## §4 Array index grammar -/

/-- Valid RFC 6901 §4 array reference tokens. -/
inductive ArrayToken where
  /-- Non-negative integer index with no leading zeros (`0` or `[1-9][0-9]*`). -/
  | index (value : Nat)
  /-- The single character `"-"`, referencing the nonexistent element after the last element. -/
  | afterLast
  deriving DecidableEq, BEq, Repr

/-- Errors when parsing a reference token as an RFC 6901 §4 array token. -/
inductive ArrayIndexError where
  | empty
  | leadingZero
  | invalidChar (char : Char)
  deriving DecidableEq, BEq, Repr

/-- Fold ASCII decimal digits into a `Nat`, rejecting any non-ASCII-digit character. -/
def parseDigitsAux (acc : Nat) : List Char → Except ArrayIndexError Nat
  | [] => .ok acc
  | c :: rest =>
    if '0' ≤ c && c ≤ '9' then
      parseDigitsAux (acc * 10 + (c.toNat - '0'.toNat)) rest
    else
      .error (.invalidChar c)

/-- Parse a decoded reference token as an RFC 6901 §4 array token:
`array-index = %x30 / ( %x31-39 *(%x30-39) )` or `"-"`. -/
def parseArrayToken (token : String) : Except ArrayIndexError ArrayToken :=
  match token.toList with
  | [] => .error .empty
  | ['-'] => .ok .afterLast
  | ['0'] => .ok (.index 0)
  | '0' :: rest =>
    match parseDigitsAux 0 rest with
    | .ok _ => .error .leadingZero
    | .error e => .error e
  | c :: rest =>
    if '1' ≤ c && c ≤ '9' then
      ArrayToken.index <$> parseDigitsAux (c.toNat - '0'.toNat) rest
    else
      .error (.invalidChar c)

/-! ## §4 Typed resolution interface -/

/-- Container kind of a JSON value for RFC 6901 §4 evaluation. -/
inductive ValueKind where
  | object
  | array
  | scalar
  deriving DecidableEq, BEq, Repr

/-- Exact structural observation of a JSON value for RFC 6901 §4 evaluation. -/
inductive ValueView (V : Type u) where
  | object (members : List (String × V))
  | array (elements : Array V)
  | scalar
  deriving Repr

/-- Exact outcome of looking up a member name in a JSON object (RFC 6901 §4). -/
inductive ObjectLookup (V : Type u) where
  /-- Exactly one member matched under character-by-character Unicode equality. -/
  | unique (value : V)
  /-- Multiple members matched the same exact name (RFC 6901 §4 evaluation error). -/
  | duplicate (count : Nat)
  /-- No member matched. -/
  | missing
  deriving DecidableEq, BEq, Repr

/-- Typeclass for JSON value types that can be evaluated by RFC 6901 JSON Pointers.

Implementing `view` exposes the exact container kind, object member list (preserving
duplicates whenever the underlying value type does), and array elements. All derived
observers (`kind`, `objectMembers?`, `arrayElements?`, `lookupObject`, `lookupArray`)
and `resolve` are defined canonically from `view`. -/
class JsonPointerView (V : Type u) where
  view : V → ValueView V

/-- Classify a `ValueView` into its `ValueKind`. -/
def ValueView.kind {V : Type u} : ValueView V → ValueKind
  | .object _ => .object
  | .array _ => .array
  | .scalar => .scalar

/-- Observe the container kind of a JSON value. -/
def kind {V : Type u} [JsonPointerView V] (v : V) : ValueKind :=
  (JsonPointerView.view v).kind

/-- Observe the object member list if `v` is an object, otherwise `none`. -/
def objectMembers? {V : Type u} [JsonPointerView V] (v : V) : Option (List (String × V)) :=
  match JsonPointerView.view v with
  | .object members => some members
  | _ => none

/-- Observe the array elements if `v` is an array, otherwise `none`. -/
def arrayElements? {V : Type u} [JsonPointerView V] (v : V) : Option (Array V) :=
  match JsonPointerView.view v with
  | .array elems => some elems
  | _ => none

/-- Exact character-by-character Unicode member lookup (no normalization).
Reports `.duplicate count` if more than one member has the exact key `key`. -/
def lookupMembers {V : Type u} (members : List (String × V)) (key : String) : ObjectLookup V :=
  match members.filter (fun p => p.1 == key) with
  | [] => .missing
  | [(_, val)] => .unique val
  | matches_ => .duplicate matches_.length

/-- Look up a member name if `v` is an object; returns `none` if `v` is not an object. -/
def lookupObject {V : Type u} [JsonPointerView V] (v : V) (key : String) :
    Option (ObjectLookup V) :=
  (objectMembers? v).map fun members => lookupMembers members key

/-- Look up a 0-based index if `v` is an array; returns `none` if `v` is not an array,
and `some none` if the index is out of bounds. -/
def lookupArray {V : Type u} [JsonPointerView V] (v : V) (idx : Nat) :
    Option (Option V) :=
  (arrayElements? v).map fun elems => elems[idx]?

/-- Errors during RFC 6901 §4 evaluation of a `JsonPointer` against a JSON value. -/
inductive ResolveError where
  /-- Attempted to descend into a scalar (null, bool, number, or string). -/
  | notAContainer (step : Nat) (token : String)
  /-- Object does not contain a member with the exact token name. -/
  | missingMember (step : Nat) (token : String)
  /-- Object contains multiple members with the exact token name (RFC 6901 §4). -/
  | duplicateMember (step : Nat) (token : String) (count : Nat)
  /-- Token is not a valid RFC 6901 §4 array index or `"-"`. -/
  | invalidArrayIndex (step : Nat) (token : String) (error : ArrayIndexError)
  /-- Token `"-"` refers to the nonexistent element after the end of the array (RFC 6901 §4). -/
  | afterLastArrayElement (step : Nat)
  /-- Array index is `≥ array.size`. -/
  | arrayIndexOutOfBounds (step : Nat) (index : Nat) (length : Nat)
  deriving DecidableEq, BEq, Repr

/-- Evaluate a single decoded reference token against `v` at 0-based token position `step`. -/
def resolveStep {V : Type u} [JsonPointerView V] (step : Nat) (v : V) (token : String) :
    Except ResolveError V :=
  match JsonPointerView.view v with
  | .object members =>
    match lookupMembers members token with
    | .unique val => .ok val
    | .missing => .error (.missingMember step token)
    | .duplicate count => .error (.duplicateMember step token count)
  | .array elems =>
    match parseArrayToken token with
    | .error e => .error (.invalidArrayIndex step token e)
    | .ok .afterLast => .error (.afterLastArrayElement step)
    | .ok (.index idx) =>
      if h : idx < elems.size then
        .ok elems[idx]
      else
        .error (.arrayIndexOutOfBounds step idx elems.size)
  | .scalar =>
    .error (.notAContainer step token)

/-- Step-indexed recursive evaluation of decoded tokens. -/
def resolveAux {V : Type u} [JsonPointerView V] (step : Nat) (v : V) :
    List String → Except ResolveError V
  | [] => .ok v
  | tok :: rest => do
    let next ← resolveStep step v tok
    resolveAux (step + 1) next rest

/-- Evaluate a parsed RFC 6901 `JsonPointer` against a JSON document `doc`. -/
def resolve {V : Type u} [JsonPointerView V] (doc : V) (ptr : JsonPointer) :
    Except ResolveError V :=
  resolveAux 0 doc ptr.tokens

/-! ## Standard `JsonPointerView` instances -/

/-- `JsonPointerView` for `Lean.Json`.
Note: `Lean.Json.obj` is backed by `Std.TreeMap.Raw`, which deduplicates keys at JSON
parse time; use `OrderedJson` when duplicate-member rejection on parsed JSON is needed. -/
instance : JsonPointerView Lean.Json where
  view
    | .obj kvs => .object kvs.toList
    | .arr elems => .array elems
    | .null | .bool _ | .num _ | .str _ => .scalar

/-- `JsonPointerView` for `OrderedJson`, preserving member order and duplicate keys. -/
instance : JsonPointerView OrderedJson where
  view
    | .object members => .object members
    | .array elems => .array elems.toArray
    | .null | .bool _ | .number _ | .str _ => .scalar

/-! ## §6 URI fragment identifier representation -/

/-- Errors when parsing a URI fragment identifier JSON Pointer (RFC 6901 §6). -/
inductive UriFragmentError where
  /-- Fragment representation did not begin with `'#'`. -/
  | missingLeadingHash
  /-- Unencoded character not allowed in RFC 3986 `fragment`. -/
  | invalidFragmentChar (offset : Nat) (char : Char)
  /-- `'%'` not followed by two ASCII hexadecimal digits. -/
  | invalidPercentEncoding (offset : Nat)
  /-- Percent-decoded octets are not valid RFC 3629 UTF-8. -/
  | invalidUtf8 (error : Utf8Error)
  /-- Decoded UTF-8 string is not a valid RFC 6901 §3 JSON Pointer. -/
  | invalidPointer (error : ParseError)
  deriving DecidableEq, BEq, Repr

/-- True iff `b` is allowed unencoded in an RFC 3986 `fragment`
(`unreserved / sub-delims / ":" / "@" / "/" / "?"`). -/
def isUriFragmentUnencodedByte (b : UInt8) : Bool :=
  let n := b.toNat
  -- ALPHA
  (0x41 ≤ n && n ≤ 0x5A) || (0x61 ≤ n && n ≤ 0x7A) ||
  -- DIGIT
  (0x30 ≤ n && n ≤ 0x39) ||
  -- unreserved punctuation: - . _ ~
  b == 0x2D || b == 0x2E || b == 0x5F || b == 0x7E ||
  -- sub-delims: ! $ & ' ( ) * + , ; =
  b == 0x21 || b == 0x24 || b == 0x26 || b == 0x27 || b == 0x28 || b == 0x29 ||
  b == 0x2A || b == 0x2B || b == 0x2C || b == 0x3B || b == 0x3D ||
  -- pchar extras and fragment extras: : @ / ?
  b == 0x3A || b == 0x40 || b == 0x2F || b == 0x3F

/-- True iff `c` is an ASCII character allowed unencoded in an RFC 3986 `fragment`. -/
def isUriFragmentUnencodedChar (c : Char) : Bool :=
  c.toNat < 128 && isUriFragmentUnencodedByte (UInt8.ofNat c.toNat)

/-- Strictly percent-decode an RFC 3986 fragment body into raw octets. -/
def percentDecodeFragmentAux (offset : Nat) (acc : List UInt8) :
    List Char → Except UriFragmentError (List UInt8)
  | [] => .ok acc.reverse
  | '%' :: h1 :: h2 :: rest =>
    match JsonStringLiteral.hexDigit? h1, JsonStringLiteral.hexDigit? h2 with
    | some hi, some lo =>
      percentDecodeFragmentAux (offset + 3) (UInt8.ofNat (hi * 16 + lo) :: acc) rest
    | _, _ => .error (.invalidPercentEncoding offset)
  | '%' :: _ => .error (.invalidPercentEncoding offset)
  | c :: rest =>
    if isUriFragmentUnencodedChar c then
      percentDecodeFragmentAux (offset + 1) (UInt8.ofNat c.toNat :: acc) rest
    else
      .error (.invalidFragmentChar offset c)

/-- Parse a URI fragment body (without the leading `'#'`) per RFC 6901 §6:
1. Validate RFC 3986 fragment syntax and percent-decode into octets.
2. Decode octets as strict RFC 3629 UTF-8.
3. Parse the resulting string as an RFC 6901 §3 JSON Pointer. -/
def parseUriFragmentBody (body : String) : Except UriFragmentError JsonPointer := do
  let bytes ← percentDecodeFragmentAux 0 [] body.toList
  let decoded ←
    match Utf8.decodeList bytes with
    | .ok s => .ok s
    | .error e => .error (.invalidUtf8 e)
  match parse decoded with
  | .ok ptr => .ok ptr
  | .error e => .error (.invalidPointer e)

/-- Parse a URI fragment identifier representation (`#...`) per RFC 6901 §6. -/
def parseUriFragment (fragment : String) : Except UriFragmentError JsonPointer :=
  match fragment.toList with
  | '#' :: rest => parseUriFragmentBody (String.ofList rest)
  | _ => .error .missingLeadingHash

/-- Percent-encode UTF-8 bytes into RFC 3986 fragment characters (uppercase hex). -/
def percentEncodeFragmentChars (bytes : List UInt8) : List Char :=
  bytes.flatMap fun b =>
    if isUriFragmentUnencodedByte b then
      [Char.ofNat b.toNat]
    else
      let n := b.toNat
      ['%', JsonStringLiteral.hexCharUpper (n >>> 4), JsonStringLiteral.hexCharUpper n]

/-- Percent-encode UTF-8 bytes into an RFC 3986 fragment body (uppercase hex). -/
def percentEncodeFragmentBytes (bytes : List UInt8) : String :=
  String.ofList (percentEncodeFragmentChars bytes)

/-- Encode a `JsonPointer` as an RFC 6901 §6 URI fragment body (without leading `'#'`). -/
def toUriFragmentBody (ptr : JsonPointer) : String :=
  percentEncodeFragmentBytes (Utf8.encodeList (render ptr))

/-- Encode a `JsonPointer` as an RFC 6901 §6 URI fragment identifier (`#...`). -/
def toUriFragment (ptr : JsonPointer) : String :=
  String.ofList ('#' :: percentEncodeFragmentChars (Utf8.encodeList (render ptr)))

/-- Parse a URI fragment identifier from raw UTF-8/ASCII bytes. -/
def parseUriFragmentBytes (bytes : ByteArray) : Except UriFragmentError JsonPointer := do
  let text ←
    match Utf8.decode bytes with
    | .ok s => .ok s
    | .error e => .error (.invalidUtf8 e)
  parseUriFragment text

/-- Encode a `JsonPointer` as raw UTF-8/ASCII URI fragment identifier bytes (`#...`). -/
def toUriFragmentBytes (ptr : JsonPointer) : ByteArray :=
  Utf8.encode (toUriFragment ptr)

/-! ## §5 JSON string representation (layered decode/encode) -/

/-- Errors when decoding a JSON Pointer from its RFC 6901 §5 JSON string representation. -/
inductive JsonStringPointerError where
  | invalidUtf8 (error : Utf8Error)
  | invalidJsonString (error : JsonStringLiteralError)
  | invalidPointer (error : ParseError)
  deriving DecidableEq, BEq, Repr

/-- Parse an RFC 6901 §5 JSON string representation (including surrounding `"..."` quotes):
1. Decode the RFC 8259 JSON string literal layer.
2. Parse the decoded string as an RFC 6901 §3 JSON Pointer. -/
def parseJsonStringLiteral (literal : String) : Except JsonStringPointerError JsonPointer := do
  let decoded ←
    match JsonStringLiteral.decode literal with
    | .ok s => .ok s
    | .error e => .error (.invalidJsonString e)
  match parse decoded with
  | .ok ptr => .ok ptr
  | .error e => .error (.invalidPointer e)

/-- Encode a `JsonPointer` as an RFC 6901 §5 JSON string literal (with surrounding quotes):
1. Render the pointer per RFC 6901 §3.
2. Encode as an RFC 8259 JSON string literal. -/
def toJsonStringLiteral (ptr : JsonPointer) : String :=
  JsonStringLiteral.encode (render ptr)

/-- Parse an RFC 6901 §5 JSON string literal from raw UTF-8 bytes. -/
def parseJsonStringBytes (bytes : ByteArray) : Except JsonStringPointerError JsonPointer := do
  let text ←
    match Utf8.decode bytes with
    | .ok s => .ok s
    | .error e => .error (.invalidUtf8 e)
  parseJsonStringLiteral text

/-- Encode a `JsonPointer` as raw UTF-8 bytes of an RFC 6901 §5 JSON string literal. -/
def toJsonStringBytes (ptr : JsonPointer) : ByteArray :=
  Utf8.encode (toJsonStringLiteral ptr)

/-! ## Raw pointer byte APIs -/

/-- Errors when parsing a plain RFC 6901 JSON Pointer from raw UTF-8 bytes. -/
inductive BytesParseError where
  | invalidUtf8 (error : Utf8Error)
  | invalidPointer (error : ParseError)
  deriving DecidableEq, BEq, Repr

/-- Parse a plain RFC 6901 JSON Pointer from raw UTF-8 bytes (strict UTF-8, no BOM stripping). -/
def parseBytes (bytes : ByteArray) : Except BytesParseError JsonPointer := do
  let text ←
    match Utf8.decode bytes with
    | .ok s => .ok s
    | .error e => .error (.invalidUtf8 e)
  match parse text with
  | .ok ptr => .ok ptr
  | .error e => .error (.invalidPointer e)

/-- Encode a `JsonPointer` as canonical plain RFC 6901 UTF-8 bytes. -/
def toBytes (ptr : JsonPointer) : ByteArray :=
  Utf8.encode (render ptr)

/-! ## Combined and JSON document byte APIs -/

/-- End-to-end errors for parsing documents/pointers and evaluating JSON Pointers. -/
inductive DocumentError where
  | invalidDocumentUtf8 (error : Utf8Error)
  | invalidDocumentJson (message : String)
  | invalidPointer (error : ParseError)
  | invalidPointerBytes (error : BytesParseError)
  | invalidUriFragment (error : UriFragmentError)
  | invalidJsonStringPointer (error : JsonStringPointerError)
  | resolve (error : ResolveError)
  deriving DecidableEq, BEq, Repr

/-- Parse and resolve a plain RFC 6901 pointer string against any `JsonPointerView` value. -/
def resolveStr {V : Type u} [JsonPointerView V] (doc : V) (ptrStr : String) :
    Except DocumentError V :=
  match parse ptrStr with
  | .error e => .error (.invalidPointer e)
  | .ok ptr =>
    match resolve doc ptr with
    | .ok v => .ok v
    | .error e => .error (.resolve e)

/-- Parse and resolve an RFC 6901 §6 URI fragment identifier against any `JsonPointerView`. -/
def resolveUriFragment {V : Type u} [JsonPointerView V] (doc : V) (fragment : String) :
    Except DocumentError V :=
  match parseUriFragment fragment with
  | .error e => .error (.invalidUriFragment e)
  | .ok ptr =>
    match resolve doc ptr with
    | .ok v => .ok v
    | .error e => .error (.resolve e)

/-- Parse and resolve an RFC 6901 §5 JSON string literal against any `JsonPointerView`. -/
def resolveJsonString {V : Type u} [JsonPointerView V] (doc : V) (jsonStr : String) :
    Except DocumentError V :=
  match parseJsonStringLiteral jsonStr with
  | .error e => .error (.invalidJsonStringPointer e)
  | .ok ptr =>
    match resolve doc ptr with
    | .ok v => .ok v
    | .error e => .error (.resolve e)

/-- Decode strict UTF-8 document bytes and parse as `Lean.Json` (no BOM stripping). -/
def parseLeanJsonBytes (docBytes : ByteArray) : Except DocumentError Lean.Json := do
  let text ←
    match Utf8.decode docBytes with
    | .ok s => .ok s
    | .error e => .error (.invalidDocumentUtf8 e)
  match Lean.Json.parse text with
  | .ok j => .ok j
  | .error msg => .error (.invalidDocumentJson msg)

/-- Decode strict UTF-8 document bytes and parse as duplicate-preserving `OrderedJson`
(no BOM stripping). -/
def parseOrderedJsonBytes (docBytes : ByteArray) : Except DocumentError OrderedJson := do
  let text ←
    match Utf8.decode docBytes with
    | .ok s => .ok s
    | .error e => .error (.invalidDocumentUtf8 e)
  match OrderedJson.parse text with
  | .ok j => .ok j
  | .error msg => .error (.invalidDocumentJson msg)

/-- Resolve a `JsonPointer` against raw UTF-8 JSON document bytes (`Lean.Json`). -/
def resolveLeanJsonBytes (docBytes : ByteArray) (ptr : JsonPointer) :
    Except DocumentError Lean.Json := do
  let doc ← parseLeanJsonBytes docBytes
  match resolve doc ptr with
  | .ok v => .ok v
  | .error e => .error (.resolve e)

/-- Resolve plain UTF-8 pointer bytes against raw UTF-8 JSON document bytes (`Lean.Json`). -/
def resolveLeanJsonBytesWithPointerBytes (docBytes ptrBytes : ByteArray) :
    Except DocumentError Lean.Json := do
  let ptr ←
    match parseBytes ptrBytes with
    | .ok p => .ok p
    | .error e => .error (.invalidPointerBytes e)
  resolveLeanJsonBytes docBytes ptr

/-- Resolve URI fragment bytes against raw UTF-8 JSON document bytes (`Lean.Json`). -/
def resolveLeanJsonBytesWithUriFragmentBytes (docBytes fragBytes : ByteArray) :
    Except DocumentError Lean.Json := do
  let ptr ←
    match parseUriFragmentBytes fragBytes with
    | .ok p => .ok p
    | .error e => .error (.invalidUriFragment e)
  resolveLeanJsonBytes docBytes ptr

/-- Resolve JSON string pointer bytes against raw UTF-8 JSON document bytes (`Lean.Json`). -/
def resolveLeanJsonBytesWithJsonStringBytes (docBytes jsonStrBytes : ByteArray) :
    Except DocumentError Lean.Json := do
  let ptr ←
    match parseJsonStringBytes jsonStrBytes with
    | .ok p => .ok p
    | .error e => .error (.invalidJsonStringPointer e)
  resolveLeanJsonBytes docBytes ptr

/-- Resolve a `JsonPointer` against raw UTF-8 JSON document bytes (`OrderedJson`,
preserving duplicate keys so RFC 6901 §4 duplicate-member errors are observed). -/
def resolveOrderedJsonBytes (docBytes : ByteArray) (ptr : JsonPointer) :
    Except DocumentError OrderedJson := do
  let doc ← parseOrderedJsonBytes docBytes
  match resolve doc ptr with
  | .ok v => .ok v
  | .error e => .error (.resolve e)

/-- Resolve plain UTF-8 pointer bytes against raw UTF-8 JSON document bytes (`OrderedJson`). -/
def resolveOrderedJsonBytesWithPointerBytes (docBytes ptrBytes : ByteArray) :
    Except DocumentError OrderedJson := do
  let ptr ←
    match parseBytes ptrBytes with
    | .ok p => .ok p
    | .error e => .error (.invalidPointerBytes e)
  resolveOrderedJsonBytes docBytes ptr

/-- Resolve URI fragment bytes against raw UTF-8 JSON document bytes (`OrderedJson`). -/
def resolveOrderedJsonBytesWithUriFragmentBytes (docBytes fragBytes : ByteArray) :
    Except DocumentError OrderedJson := do
  let ptr ←
    match parseUriFragmentBytes fragBytes with
    | .ok p => .ok p
    | .error e => .error (.invalidUriFragment e)
  resolveOrderedJsonBytes docBytes ptr

/-- Resolve JSON string pointer bytes against raw UTF-8 JSON document bytes (`OrderedJson`). -/
def resolveOrderedJsonBytesWithJsonStringBytes (docBytes jsonStrBytes : ByteArray) :
    Except DocumentError OrderedJson := do
  let ptr ←
    match parseJsonStringBytes jsonStrBytes with
    | .ok p => .ok p
    | .error e => .error (.invalidJsonStringPointer e)
  resolveOrderedJsonBytes docBytes ptr

end Silmaril.Formats.JsonPointer
