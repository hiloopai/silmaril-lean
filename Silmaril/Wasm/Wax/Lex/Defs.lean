module

public import Silmaril.Wasm.Wax.Syntax.Defs

@[expose] public section

/-! # Wax lexer

An executable transcription of `src/lib-wax/lexer.ml` (Wax `v0.3.0`). The upstream lexer is
a `sedlex` longest-match automaton; here every rule computes the length of its longest match
at the current position, and the longest wins, ties going to the earlier rule (keywords
before identifiers), as in `sedlex`.

* Input is a Lean `String`, i.e. a sequence of Unicode scalar values. Byte input is decoded
  first by `Wax.decodeUtf8`, Lean's strict UTF-8 decoder: upstream likewise rejects malformed
  input ("Input file contains malformed UTF-8 byte sequences"), including overlong forms and
  encoded surrogates, and treats a byte-order mark as an unexpected character.
* Whitespace is space and tab; newlines are `\r`, `\n`, `\r\n`; line comments `//` and nested
  block comments `/* … */` are skipped (comments are trivia upstream).
* **Documented divergence:** upstream accepts non-ASCII identifier characters that satisfy
  Unicode `XID_Start`/`XID_Continue`. This lexer accepts only ASCII identifiers and reports
  any non-ASCII character outside strings, character literals and comments as unexpected.
-/

namespace Silmaril.Wasm.Wax

/-- Tokens (`Tokens` of `parser.mly`). Keywords and punctuation keep their spelling. -/
inductive Tok where
  | ident (name : String)
  | int (text : String)
  | float (text : String)
  | str (bytes : List UInt8)
  | char (c : Char)
  | kw (word : String)
  | sym (text : String)
  | eof
  deriving DecidableEq, Repr, Inhabited

/-- A token and the character offset at which it starts. -/
structure Token where
  tok : Tok
  pos : Nat
  deriving Repr, Inhabited

/-- Keywords of `lexer.ml`, in rule order. -/
def keywords : List String :=
  ["null", "inf", "nan", "tag", "fn", "mut", "type", "rec", "open", "nop", "unreachable",
   "do", "while", "loop", "if", "else", "let", "const", "as", "is", "become", "br", "br_if",
   "br_table", "dispatch", "match", "br_on_null", "br_on_non_null", "br_on_cast",
   "br_on_cast_fail", "return", "try", "try_legacy", "catch", "throw", "throw_ref", "cont",
   "suspend", "on", "memory", "import", "pagesize", "shared", "descriptor", "describes",
   "data", "table", "elem"]

/-- Punctuation and operator tokens of `lexer.ml`. -/
def symbols : List String :=
  [";", "#", "?", "(", ")", "{", "}", "[", "]", ",", "::", ":", "->", "=>", "=", ":=", "@",
   "'", ".", "..", "!", "+", "++", "+=", "-", "-=", "*", "*=", "/", "/=", "/s", "/s=", "/u",
   "/u=", "%s", "%s=", "%u", "%u=", "&", "&=", "|", "|=", "^", "^=", "<<", "<<=", ">>s",
   ">>s=", ">>u", ">>u=", "==", "!=", "_", ">", ">s", ">u", "<", "<s", "<u", ">=", ">=s",
   ">=u", "<=", "<=s", "<=u"]

namespace Lex

def isDigit (c : Char) : Bool := '0' ≤ c && c ≤ '9'
def isHex (c : Char) : Bool := isDigit c || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')
def isLetter (c : Char) : Bool := ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')
def isIdCont (c : Char) : Bool := isLetter c || isDigit c || c == '_' || c == '\''

/-- Longest match of `d (_? d)*` for a digit class `d`. -/
def digitsLen (p : Char → Bool) : List Char → Nat
  | c :: rest => if p c then 1 + digitsTail p rest else 0
  | [] => 0
where
  digitsTail (p : Char → Bool) : List Char → Nat
    | c :: rest => if p c then 1 + digitsTail p rest
        else if c == '_' then
          match rest with
          | d :: rest' => if p d then 2 + digitsTail p rest' else 0
          | [] => 0
        else 0
    | [] => 0

/-- `num` / `hexnum`. -/
def numLen (cs : List Char) : Nat := digitsLen isDigit cs
def hexnumLen (cs : List Char) : Nat := digitsLen isHex cs

/-- `int = num | "0x" hexnum`. -/
def intLen (cs : List Char) : Nat :=
  let dec := numLen cs
  match cs with
  | '0' :: 'x' :: rest => let h := hexnumLen rest; if h > 0 then max dec (2 + h) else dec
  | _ => dec

/-- An exponent `(e|E) sign num` (or `p|P` for hexadecimal floats). -/
def expLen (marker : Char → Bool) : List Char → Nat
  | c :: rest =>
    if marker c then
      let (signLen, rest') := match rest with
        | '+' :: r => (1, r) | '-' :: r => (1, r) | r => (0, r)
      let n := numLen rest'
      if n > 0 then 1 + signLen + n else 0
    else 0
  | [] => 0

/-- `mant (. mant?)? exp | mant . mant?` with the given mantissa scanner. -/
def floatShape (mant : List Char → Nat) (marker : Char → Bool) (cs : List Char) : Nat :=
  let m := mant cs
  if m = 0 then 0 else
  let afterM := cs.drop m
  let (dotLen, afterDot) := match afterM with
    | '.' :: r => let f := mant r; (1 + f, r.drop f)
    | _ => (0, afterM)
  let e := expLen marker afterDot
  if e > 0 then m + dotLen + e
  else if dotLen > 0 then m + dotLen
  else 0

/-- `float = decfloat | hexfloat | "nan:0x" hexnum`. -/
def floatLen (cs : List Char) : Nat :=
  let dec := floatShape numLen (fun c => c == 'e' || c == 'E') cs
  let hex := match cs with
    | '0' :: 'x' :: rest =>
      let h := floatShape hexnumLen (fun c => c == 'p' || c == 'P') rest
      if h > 0 then 2 + h else 0
    | _ => 0
  let nan := match cs with
    | 'n' :: 'a' :: 'n' :: ':' :: '0' :: 'x' :: rest =>
      let h := hexnumLen rest; if h > 0 then 6 + h else 0
    | _ => 0
  max dec (max hex nan)

/-- `ident = id_start id_cont* | '_' id_cont+` (ASCII; see the module note). -/
def identLen : List Char → Nat
  | c :: rest =>
    if isLetter c then 1 + (rest.takeWhile isIdCont).length
    else if c == '_' then
      let n := (rest.takeWhile isIdCont).length
      if n > 0 then 1 + n else 0
    else 0
  | [] => 0

/-- Longest fixed token among `words` that is a prefix of `cs`. -/
def longestWord (words : List String) (cs : List Char) : Option String :=
  words.foldl (fun best w =>
    if w.toList.isPrefixOf cs then
      match best with
      | some b => if w.length > b.length then some w else best
      | none => some w
    else best) none

def hexVal (c : Char) : Nat :=
  if isDigit c then c.toNat - '0'.toNat
  else if 'a' ≤ c && c ≤ 'f' then c.toNat - 'a'.toNat + 10
  else c.toNat - 'A'.toNat + 10

def hexValue (cs : List Char) : Nat :=
  cs.foldl (fun acc c => if c == '_' then acc else acc * 16 + hexVal c) 0

/-- `Unicode.scalar_of_hex`: a Unicode scalar value. -/
def scalarOfHex (cs : List Char) : Option Char :=
  let n := hexValue cs
  if n.isValidChar then some (Char.ofNat n) else none

/-- A string-literal character that is taken literally (`Sub (any, 0..31 | 0x7f | '"' | '\\')`). -/
def plainChar (c : Char) : Bool := c.toNat ≥ 32 && c.toNat ≠ 0x7f && c ≠ '"' && c ≠ '\\'

def utf8 (c : Char) : List UInt8 := (String.singleton c).toUTF8.toList

/-- The body of a string literal after the opening quote: its bytes and the number of
characters consumed, including the closing quote. -/
def stringBody : Nat → List Char → Nat → List UInt8 → Except String (List UInt8 × Nat)
  | 0, _, _, _ => .error "Malformed string."
  | _ + 1, '"' :: _, n, acc => .ok (acc, n + 1)
  | fuel + 1, '\\' :: 't' :: rest, n, acc => stringBody fuel rest (n + 2) (acc ++ [9])
  | fuel + 1, '\\' :: 'n' :: rest, n, acc => stringBody fuel rest (n + 2) (acc ++ [10])
  | fuel + 1, '\\' :: 'r' :: rest, n, acc => stringBody fuel rest (n + 2) (acc ++ [13])
  | fuel + 1, '\\' :: '\'' :: rest, n, acc => stringBody fuel rest (n + 2) (acc ++ [39])
  | fuel + 1, '\\' :: '"' :: rest, n, acc => stringBody fuel rest (n + 2) (acc ++ [34])
  | fuel + 1, '\\' :: '\\' :: rest, n, acc => stringBody fuel rest (n + 2) (acc ++ [92])
  | fuel + 1, '\\' :: 'x' :: a :: b :: rest, n, acc =>
    if isHex a && isHex b then
      stringBody fuel rest (n + 4) (acc ++ [(hexVal a * 16 + hexVal b).toUInt8])
    else .error "Malformed string."
  | fuel + 1, '\\' :: 'u' :: '{' :: rest, n, acc =>
    let h := hexnumLen rest
    match rest.drop h with
    | '}' :: rest' =>
      if h = 0 then .error "Malformed string." else
      match scalarOfHex (rest.take h) with
      | some c => stringBody fuel rest' (n + 4 + h) (acc ++ utf8 c)
      | none => .error "Malformed Unicode escape."
    | _ => .error "Malformed string."
  | fuel + 1, c :: rest, n, acc =>
    if plainChar c then stringBody fuel rest (n + 1) (acc ++ utf8 c) else .error "Malformed string."
  | _ + 1, [], _, _ => .error "Malformed string."

/-- A character literal starting at a `'`: its value and length, if one matches. Like
upstream, a matched `\\x` escape above 127 and a `\\u{…}` escape that is not a scalar value
are errors. -/
def charLit : List Char → Except String (Option (Char × Nat))
  | '\'' :: '\\' :: 't' :: '\'' :: _ => .ok (some ('\t', 4))
  | '\'' :: '\\' :: 'n' :: '\'' :: _ => .ok (some ('\n', 4))
  | '\'' :: '\\' :: 'r' :: '\'' :: _ => .ok (some ('\r', 4))
  | '\'' :: '\\' :: '\'' :: '\'' :: _ => .ok (some ('\'', 4))
  | '\'' :: '\\' :: '"' :: '\'' :: _ => .ok (some ('"', 4))
  | '\'' :: '\\' :: '\\' :: '\'' :: _ => .ok (some ('\\', 4))
  | '\'' :: '\\' :: 'x' :: a :: b :: '\'' :: _ =>
    if isHex a && isHex b then
      let n := hexVal a * 16 + hexVal b
      if n > 127 then .error "Invalid Unicode character." else .ok (some (Char.ofNat n, 6))
    else .ok none
  | '\'' :: '\\' :: 'u' :: '{' :: rest =>
    let h := hexnumLen rest
    match rest.drop h with
    | '}' :: '\'' :: _ =>
      if h = 0 then .ok none else
      match scalarOfHex (rest.take h) with
      | some c => .ok (some (c, 6 + h))
      | none => .error "Malformed Unicode escape."
    | _ => .ok none
  | '\'' :: c :: '\'' :: _ => .ok (if plainChar c then some (c, 3) else none)
  | _ => .ok none

/-- The length of a nested block comment starting after its `/*`, including the closing
`*/`: `depth` counts the comments still open. -/
def blockComment : List Char → Nat → Nat → Except String Nat
  | '*' :: '/' :: rest, depth, n =>
    if depth ≤ 1 then .ok (n + 2) else blockComment rest (depth - 1) (n + 2)
  | '/' :: '*' :: rest, depth, n => blockComment rest (depth + 1) (n + 2)
  | _ :: rest, depth, n => blockComment rest depth (n + 1)
  | [], _, _ => .error "Malformed comment: a block comment must be closed with '*/'."

/-- The length of a line comment starting at `//`, through the end of line. -/
def lineCommentLen (cs : List Char) : Nat :=
  let body := cs.takeWhile fun c => c != '\n' && c != '\r'
  let rest := cs.drop body.length
  body.length + match rest with
    | '\r' :: '\n' :: _ => 2
    | _ :: _ => 1
    | [] => 0

/-- One lexing step at a non-empty input: `none` for skipped trivia, with its length. -/
def step (cs : List Char) : Except String (Option Tok × Nat) := do
  match cs with
  | [] => .error "internal: empty input"
  | c :: rest =>
    if c == ' ' || c == '\t' || c == '\n' then return (none, 1)
    if c == '\r' then return (none, match rest with | '\n' :: _ => 2 | _ => 1)
    if c == '/' then
      match rest with
      | '/' :: _ => return (none, lineCommentLen cs)
      | '*' :: r => return (none, ← blockComment r 1 2)
      | _ => pure ()
    if c == '"' then
      let (bytes, n) ← stringBody (rest.length + 1) rest 1 []
      return (some (.str bytes), n)
    if c == '\'' then
      if let some (ch, n) := (← charLit cs) then return (some (.char ch), n)
    -- Longest match among fixed words (keywords, punctuation), numbers and identifiers.
    let word := longestWord (keywords ++ symbols) cs
    let wordLen := word.map String.length |>.getD 0
    let iLen := intLen cs
    let fLen := floatLen cs
    let idLen := identLen cs
    let best := max wordLen (max iLen (max fLen idLen))
    if best = 0 then
      .error s!"Unexpected character '{c}'."
    let text := String.ofList (cs.take best)
    -- Ties go to the earlier rule: fixed words, then int, then float, then identifiers.
    if wordLen = best then
      match word with
      | some w => return (some (if keywords.contains w then .kw w else .sym w), best)
      | none => .error "internal"
    if iLen = best then return (some (.int text), best)
    if fLen = best then return (some (.float text), best)
    return (some (.ident text), best)

/-- The token stream of a character list; `fuel` bounds the number of steps. -/
def tokens : Nat → List Char → Nat → Array Token → Except String (Array Token)
  | _, [], pos, acc => .ok (acc.push ⟨.eof, pos⟩)
  | 0, _, pos, _ => .error s!"internal: lexer fuel exhausted at {pos}"
  | fuel + 1, cs@(_ :: _), pos, acc => do
    let (t, n) ← (step cs).mapError fun e => s!"{pos}: {e}"
    if n = 0 then .error s!"internal: empty token at {pos}"
    let acc := match t with | some t => acc.push ⟨t, pos⟩ | none => acc
    tokens fuel (cs.drop n) (pos + n) acc

end Lex

/-- Lex a string (`Lexer.token`, iterated to `EOF`). Positions are character offsets. -/
def lex (s : String) : Except String (Array Token) :=
  Lex.tokens (s.length + 1) s.toList 0 #[]

/-- Strict UTF-8 decoding of a source file (`Sedlexing.Utf8`); malformed input is an error. -/
def decodeUtf8 (b : ByteArray) : Except String String :=
  match String.fromUTF8? b with
  | some s => .ok s
  | none => .error "Input file contains malformed UTF-8 byte sequences"

end Silmaril.Wasm.Wax
