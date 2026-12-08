module

public import Silmaril.Formats.JsonPointer.Defs

/-!
# RFC 6901 JSON Pointer examples and regression guards

Kernel-checked (`rfl`) and compile-time (`#guard`) examples covering:
* All 12 RFC 6901 §5 examples on the RFC example document (`OrderedJson` and `Lean.Json`),
* All 12 RFC 6901 §6 URI fragment identifier examples and canonical round-trips,
* Plain token strict `~0`/`~1` escaping and empty root/member distinction,
* Exact Unicode comparison without NFC/NFD normalization,
* Array index grammar (no leading zeros, `"-"` behavior, out-of-bounds),
* Duplicate member errors in `OrderedJson` vs deduplication in `Lean.Json`,
* Strict RFC 3986 + RFC 3629 UTF-8 URI fragment decoding,
* Layered RFC 6901 §5 JSON string literal decoding,
* Raw pointer byte and JSON document byte APIs.
-/

@[expose] public section

namespace Silmaril.Formats.JsonPointer.Examples

/-! ## RFC 6901 §5 example document -/

/-- The exact example JSON document from RFC 6901 §5. -/
def rfcDocText : String :=
  "{" ++
  "\"foo\": [\"bar\", \"baz\"]," ++
  "\"\": 0," ++
  "\"a/b\": 1," ++
  "\"c%d\": 2," ++
  "\"e^f\": 3," ++
  "\"g|h\": 4," ++
  "\"i\\\\j\": 5," ++
  "\"k\\\"l\": 6," ++
  "\" \": 7," ++
  "\"m~n\": 8" ++
  "}"

/-- Helper to evaluate a plain pointer against `rfcDocText` as `OrderedJson`. -/
def evalRfcOrdered (ptrStr : String) : Except DocumentError OrderedJson :=
  resolveOrderedJsonBytesWithPointerBytes (Utf8.encode rfcDocText) (Utf8.encode ptrStr)

/-- Helper to evaluate a URI fragment against `rfcDocText` as `OrderedJson`. -/
def evalRfcOrderedFrag (frag : String) : Except DocumentError OrderedJson :=
  resolveOrderedJsonBytesWithUriFragmentBytes (Utf8.encode rfcDocText) (Utf8.encode frag)

/-- Helper to evaluate a plain pointer against `rfcDocText` as compressed `Lean.Json`. -/
def evalRfcLean (ptrStr : String) : Except DocumentError String :=
  Lean.Json.compress <$>
    resolveLeanJsonBytesWithPointerBytes (Utf8.encode rfcDocText) (Utf8.encode ptrStr)

/-! ## All 12 RFC 6901 §5 examples (`OrderedJson` — kernel-checked `rfl`) -/

example : (evalRfcOrdered "").isOk = true := rfl
example : evalRfcOrdered "/foo" = .ok (.array [.str "bar", .str "baz"]) := rfl
example : evalRfcOrdered "/foo/0" = .ok (.str "bar") := rfl
example : evalRfcOrdered "/" = .ok (.number "0") := rfl
example : evalRfcOrdered "/a~1b" = .ok (.number "1") := rfl
example : evalRfcOrdered "/c%d" = .ok (.number "2") := rfl
example : evalRfcOrdered "/e^f" = .ok (.number "3") := rfl
example : evalRfcOrdered "/g|h" = .ok (.number "4") := rfl
example : evalRfcOrdered "/i\\j" = .ok (.number "5") := rfl
example : evalRfcOrdered "/k\"l" = .ok (.number "6") := rfl
example : evalRfcOrdered "/ " = .ok (.number "7") := rfl
example : evalRfcOrdered "/m~0n" = .ok (.number "8") := rfl

/-! ## All 12 RFC 6901 §5 examples (`Lean.Json` — kernel-checked `rfl`) -/

/-- The exact RFC 6901 §5 example document as `Lean.Json`. -/
def leanRfcDoc : Lean.Json :=
  Lean.Json.obj <| Std.TreeMap.Raw.ofList [
    ("foo", Lean.Json.arr #[Lean.Json.str "bar", Lean.Json.str "baz"]),
    ("", Lean.Json.num 0),
    ("a/b", Lean.Json.num 1),
    ("c%d", Lean.Json.num 2),
    ("e^f", Lean.Json.num 3),
    ("g|h", Lean.Json.num 4),
    ("i\\j", Lean.Json.num 5),
    ("k\"l", Lean.Json.num 6),
    (" ", Lean.Json.num 7),
    ("m~n", Lean.Json.num 8)
  ] compare

example : (resolveStr leanRfcDoc "").isOk = true := rfl
example : resolveStr leanRfcDoc "/foo" =
    .ok (Lean.Json.arr #[Lean.Json.str "bar", Lean.Json.str "baz"]) := rfl
example : resolveStr leanRfcDoc "/foo/0" = .ok (Lean.Json.str "bar") := rfl
example : resolveStr leanRfcDoc "/" = .ok (Lean.Json.num 0) := rfl
example : resolveStr leanRfcDoc "/a~1b" = .ok (Lean.Json.num 1) := rfl
example : resolveStr leanRfcDoc "/c%d" = .ok (Lean.Json.num 2) := rfl
example : resolveStr leanRfcDoc "/e^f" = .ok (Lean.Json.num 3) := rfl
example : resolveStr leanRfcDoc "/g|h" = .ok (Lean.Json.num 4) := rfl
example : resolveStr leanRfcDoc "/i\\j" = .ok (Lean.Json.num 5) := rfl
example : resolveStr leanRfcDoc "/k\"l" = .ok (Lean.Json.num 6) := rfl
example : resolveStr leanRfcDoc "/ " = .ok (Lean.Json.num 7) := rfl
example : resolveStr leanRfcDoc "/m~0n" = .ok (Lean.Json.num 8) := rfl
example : resolveUriFragment leanRfcDoc "#/c%25d" = .ok (Lean.Json.num 2) := rfl
example : resolveJsonString leanRfcDoc "\"/k\\\"l\"" = .ok (Lean.Json.num 6) := rfl

/-! ## All 12 RFC 6901 §6 URI fragment examples and canonical rendering -/

example : (evalRfcOrderedFrag "#").isOk = true := rfl
example : evalRfcOrderedFrag "#/foo" = .ok (.array [.str "bar", .str "baz"]) := rfl
example : evalRfcOrderedFrag "#/foo/0" = .ok (.str "bar") := rfl
example : evalRfcOrderedFrag "#/" = .ok (.number "0") := rfl
example : evalRfcOrderedFrag "#/a~1b" = .ok (.number "1") := rfl
example : evalRfcOrderedFrag "#/c%25d" = .ok (.number "2") := rfl
example : evalRfcOrderedFrag "#/e%5Ef" = .ok (.number "3") := rfl
example : evalRfcOrderedFrag "#/g%7Ch" = .ok (.number "4") := rfl
example : evalRfcOrderedFrag "#/i%5Cj" = .ok (.number "5") := rfl
example : evalRfcOrderedFrag "#/k%22l" = .ok (.number "6") := rfl
example : evalRfcOrderedFrag "#/%20" = .ok (.number "7") := rfl
example : evalRfcOrderedFrag "#/m~0n" = .ok (.number "8") := rfl

example : toUriFragment JsonPointer.root = "#" := rfl
example : toUriFragment (JsonPointer.ofTokens [""]) = "#/" := rfl
example : toUriFragment (JsonPointer.ofTokens ["a/b"]) = "#/a~1b" := rfl
example : toUriFragment (JsonPointer.ofTokens ["c%d"]) = "#/c%25d" := rfl
example : toUriFragment (JsonPointer.ofTokens ["e^f"]) = "#/e%5Ef" := rfl
example : toUriFragment (JsonPointer.ofTokens ["g|h"]) = "#/g%7Ch" := rfl
example : toUriFragment (JsonPointer.ofTokens ["i\\j"]) = "#/i%5Cj" := rfl
example : toUriFragment (JsonPointer.ofTokens ["k\"l"]) = "#/k%22l" := rfl
example : toUriFragment (JsonPointer.ofTokens [" "]) = "#/%20" := rfl
example : toUriFragment (JsonPointer.ofTokens ["m~n"]) = "#/m~0n" := rfl

/-! ## §3 Plain token syntax, empty root vs empty member, strict `~0`/`~1` -/

example : parse "" = .ok JsonPointer.root := rfl
example : parse "/" = .ok (JsonPointer.ofTokens [""]) := rfl
example : parse "//" = .ok (JsonPointer.ofTokens ["", ""]) := rfl
example : parse "/~0" = .ok (JsonPointer.ofTokens ["~"]) := rfl
example : parse "/~1" = .ok (JsonPointer.ofTokens ["/"]) := rfl
/-- RFC 6901 §4 ordering guard: `~01` becomes `~1`, NOT `/`. -/
example : parse "/~01" = .ok (JsonPointer.ofTokens ["~1"]) := rfl
example : parse "/~10" = .ok (JsonPointer.ofTokens ["/0"]) := rfl
example : render (JsonPointer.ofTokens ["~1", "/0", ""]) = "/~01/~10/" := rfl

example : parse "foo" = .error (.missingLeadingSlash 'f') := rfl
example : parse "0" = .error (.missingLeadingSlash '0') := rfl
example : parse "/~" = .error (.danglingTilde 1) := rfl
example : parse "/a~" = .error (.danglingTilde 2) := rfl
example : parse "/~2" = .error (.invalidEscape 2 '2') := rfl
example : parse "/~a" = .error (.invalidEscape 2 'a') := rfl
example : parse "/~~0" = .error (.invalidEscape 2 '~') := rfl

/-! ## §4 Exact Unicode comparison without normalization -/

/-- NFC `é` (`U+00E9`). -/
def nfcEAcute : String := String.ofList [Char.ofNat 0x00E9]

/-- NFD `e` + combining acute accent (`U+0065 U+0301`). -/
def nfdEAcute : String := String.ofList ['e', Char.ofNat 0x0301]

/-- Object containing both NFC and NFD spellings as distinct members. -/
def unicodeNormDoc : OrderedJson :=
  .object [(nfcEAcute, .str "nfc"), (nfdEAcute, .str "nfd")]

example : resolveStr unicodeNormDoc ("/" ++ nfcEAcute) = .ok (.str "nfc") := rfl
example : resolveStr unicodeNormDoc ("/" ++ nfdEAcute) = .ok (.str "nfd") := rfl
example :
    resolveStr (OrderedJson.object [(nfcEAcute, .str "nfc")]) ("/" ++ nfdEAcute) =
      .error (.resolve (.missingMember 0 nfdEAcute)) := rfl

/-- Supplementary-plane emoji (`U+1F600`) and NUL (`U+0000`) tokens. -/
def emojiChar : String := String.ofList [Char.ofNat 0x1F600]
def nulChar : String := String.ofList [Char.ofNat 0x0000]

example : parse ("/" ++ emojiChar ++ "/" ++ nulChar) =
    .ok (JsonPointer.ofTokens [emojiChar, nulChar]) := rfl

/-! ## §4 Array indices: no leading zeros, `"-"` behavior, bounds -/

example : parseArrayToken "0" = .ok (.index 0) := rfl
example : parseArrayToken "1" = .ok (.index 1) := rfl
example : parseArrayToken "10" = .ok (.index 10) := rfl
example : parseArrayToken "-" = .ok .afterLast := rfl
example : parseArrayToken "" = .error .empty := rfl
example : parseArrayToken "00" = .error .leadingZero := rfl
example : parseArrayToken "01" = .error .leadingZero := rfl
example : parseArrayToken "012" = .error .leadingZero := rfl
example : parseArrayToken "-0" = .error (.invalidChar '-') := rfl
example : parseArrayToken "-1" = .error (.invalidChar '-') := rfl
example : parseArrayToken "+0" = .error (.invalidChar '+') := rfl
example : parseArrayToken " 0" = .error (.invalidChar ' ') := rfl
example : parseArrayToken "0 " = .error (.invalidChar ' ') := rfl
example : parseArrayToken "0a" = .error (.invalidChar 'a') := rfl
example : parseArrayToken "abc" = .error (.invalidChar 'a') := rfl

def sampleArrayDoc : OrderedJson := .array [.str "first", .str "second"]

example : resolveStr sampleArrayDoc "/0" = .ok (.str "first") := rfl
example : resolveStr sampleArrayDoc "/1" = .ok (.str "second") := rfl
example : resolveStr sampleArrayDoc "/-" = .error (.resolve (.afterLastArrayElement 0)) := rfl
example : resolveStr sampleArrayDoc "/-/foo" =
    .error (.resolve (.afterLastArrayElement 0)) := rfl
example : resolveStr sampleArrayDoc "/2" =
    .error (.resolve (.arrayIndexOutOfBounds 0 2 2)) := rfl
example : resolveStr sampleArrayDoc "/01" =
    .error (.resolve (.invalidArrayIndex 0 "01" .leadingZero)) := rfl
example : resolveStr (OrderedJson.str "scalar") "/0" =
    .error (.resolve (.notAContainer 0 "0")) := rfl

/-! ## §4 Duplicate member errors (`OrderedJson` vs `Lean.Json`) -/

def dupDocBytes : ByteArray :=
  Utf8.encode "{\"a\": 1, \"a\": 2, \"b\": 3, \"nested\": {\"k\": 1, \"k\": 2, \"k\": 3}}"

example :
    resolveOrderedJsonBytesWithPointerBytes dupDocBytes (Utf8.encode "/a") =
      .error (.resolve (.duplicateMember 0 "a" 2)) := rfl

/-- Non-duplicate sibling member still resolves cleanly. -/
example :
    resolveOrderedJsonBytesWithPointerBytes dupDocBytes (Utf8.encode "/b") =
      .ok (.number "3") := rfl

/-- Nested duplicate member reports the exact step index and multiplicity. -/
example :
    resolveOrderedJsonBytesWithPointerBytes dupDocBytes (Utf8.encode "/nested/k") =
      .error (.resolve (.duplicateMember 1 "k" 3)) := rfl

/-- Contrast guard: `Lean.Json.obj` (`Std.TreeMap.Raw`) deduplicates duplicate keys. -/
example :
    resolveStr
      (Lean.Json.obj <| Std.TreeMap.Raw.ofList
        [("a", Lean.Json.num 1), ("a", Lean.Json.num 2)] compare)
      "/a" = .ok (Lean.Json.num 2) := rfl

/-! ## §6 Strict URI fragment percent-encoding and UTF-8 -/

example : parseUriFragment "#" = .ok JsonPointer.root := rfl
example : parseUriFragment "#/" = .ok (JsonPointer.ofTokens [""]) := rfl
/-- Percent-decoding happens before pointer splitting: `%2F` splits tokens. -/
example : parseUriFragment "#/a%2Fb" = .ok (JsonPointer.ofTokens ["a", "b"]) := rfl
/-- `%7E` decodes to `~`, so `%7E1` becomes `~1` which then unescapes to `/`. -/
example : parseUriFragment "#/a%7E1b" = .ok (JsonPointer.ofTokens ["a/b"]) := rfl
example : parseUriFragment "#/%C3%A9" = .ok (JsonPointer.ofTokens [nfcEAcute]) := rfl
example : parseUriFragment "#/%F0%9F%98%80" = .ok (JsonPointer.ofTokens [emojiChar]) := rfl

example : parseUriFragment "/foo" = .error .missingLeadingHash := rfl
example : parseUriFragment "#/ " = .error (.invalidFragmentChar 1 ' ') := rfl
example : parseUriFragment "#/e^f" = .error (.invalidFragmentChar 2 '^') := rfl
example : parseUriFragment "#/g|h" = .error (.invalidFragmentChar 2 '|') := rfl
example : parseUriFragment "#/i\\j" = .error (.invalidFragmentChar 2 '\\') := rfl
example : parseUriFragment "#/k\"l" = .error (.invalidFragmentChar 2 '"') := rfl
example : parseUriFragment ("#/" ++ nfcEAcute) =
    .error (.invalidFragmentChar 1 (Char.ofNat 0x00E9)) := rfl
example : parseUriFragment "#/%" = .error (.invalidPercentEncoding 1) := rfl
example : parseUriFragment "#/%2" = .error (.invalidPercentEncoding 1) := rfl
example : parseUriFragment "#/%GG" = .error (.invalidPercentEncoding 1) := rfl

/-- Strict RFC 3629 UTF-8 rejection after percent-decoding. -/
example : parseUriFragment "#/%C0%AF" = .error (.invalidUtf8 (.overlong 1)) := rfl
example : parseUriFragment "#/%E0%80%AF" = .error (.invalidUtf8 (.overlong 1)) := rfl
example : parseUriFragment "#/%F0%80%80%AF" = .error (.invalidUtf8 (.overlong 1)) := rfl
example : parseUriFragment "#/%ED%A0%80" = .error (.invalidUtf8 (.surrogate 1 0xD800)) := rfl
example : parseUriFragment "#/%F4%90%80%80" =
    .error (.invalidUtf8 (.outOfRange 1 0x110000)) := rfl
example : parseUriFragment "#/%C3" = .error (.invalidUtf8 (.truncated 1)) := rfl
example : parseUriFragment "#/%80" =
    .error (.invalidUtf8 (.unexpectedContinuation 1 0x80)) := rfl
example : parseUriFragment "#/%FF" =
    .error (.invalidUtf8 (.invalidLeadByte 1 0xFF)) := rfl

/-! ## §5 JSON string representation layer separation -/

example : parseJsonStringLiteral "\"\"" = .ok JsonPointer.root := rfl
example : parseJsonStringLiteral "\"/a~1b\"" = .ok (JsonPointer.ofTokens ["a/b"]) := rfl
/-- JSON string layer decodes `\u007e` → `~`, then pointer layer decodes `~1` → `/`. -/
example : parseJsonStringLiteral "\"/\\u007e1\"" = .ok (JsonPointer.ofTokens ["/"]) := rfl
/-- JSON string layer decodes `\u002f` → `/`, producing two empty tokens. -/
example : parseJsonStringLiteral "\"/\\u002f\"" = .ok (JsonPointer.ofTokens ["", ""]) := rfl
example : parseJsonStringLiteral "\"/k\\\"l\"" = .ok (JsonPointer.ofTokens ["k\"l"]) := rfl
example : parseJsonStringLiteral "\"/i\\\\j\"" = .ok (JsonPointer.ofTokens ["i\\j"]) := rfl
/-- Valid UTF-16 surrogate pair in JSON string literal. -/
example : parseJsonStringLiteral "\"/\\uD83D\\uDE00\"" =
    .ok (JsonPointer.ofTokens [emojiChar]) := rfl
/-- Lone surrogates and unescaped controls rejected at JSON string layer. -/
example : parseJsonStringLiteral "\"/\\uD800\"" =
    .error (.invalidJsonString (.loneSurrogate 2 0xD800)) := rfl
example : parseJsonStringLiteral "\"/\\uDC00\"" =
    .error (.invalidJsonString (.loneSurrogate 2 0xDC00)) := rfl
example : parseJsonStringLiteral "/a~1b" =
    .error (.invalidJsonString .missingOpeningQuote) := rfl
example : parseJsonStringLiteral "\"/a\" trailing" =
    .error (.invalidJsonString (.trailingInput 4)) := rfl
example :
    parseJsonStringLiteral
      (toJsonStringLiteral (JsonPointer.ofTokens ["k\"l", "i\\j", "a/b"])) =
      .ok (JsonPointer.ofTokens ["k\"l", "i\\j", "a/b"]) := rfl

/-! ## Raw bytes and JSON document byte APIs -/

example :
    parseBytes (toBytes (JsonPointer.ofTokens [nfcEAcute, emojiChar, "a/b", "m~n"])) =
      .ok (JsonPointer.ofTokens [nfcEAcute, emojiChar, "a/b", "m~n"]) := rfl

example :
    parseBytes (ByteArray.mk #[0x2F, 0xFF]) =
      .error (.invalidUtf8 (.invalidLeadByte 1 0xFF)) := rfl

/-- Leading UTF-8 BOM is not stripped; U+FEFF is not `'/'`. -/
example :
    parseBytes (ByteArray.mk #[0xEF, 0xBB, 0xBF, 0x2F]) =
      .error (.invalidPointer (.missingLeadingSlash (Char.ofNat 0xFEFF))) := rfl

example :
    resolveOrderedJsonBytesWithJsonStringBytes
      (Utf8.encode rfcDocText) (Utf8.encode "\"/k\\\"l\"") =
      .ok (.number "6") := rfl

example :
    resolveOrderedJsonBytes (ByteArray.mk #[0xFF]) JsonPointer.root =
      .error (.invalidDocumentUtf8 (.invalidLeadByte 0 0xFF)) := rfl

end Silmaril.Formats.JsonPointer.Examples
