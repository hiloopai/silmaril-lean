module

public import Silmaril.Formats.Css.Syntax.Defs

/-! # The CSS Syntax Level 3 tokenizer (§4)

`tokenize` turns filtered code points (§3.3) into located tokens and parse-error
diagnostics. Each definition below follows one algorithm of §4.3 and is named
after it. The input stream is a `List Char`; "consume" is taking the head,
"reconsume" is not taking it, and the conceptual EOF code point is the empty
list. The `unicodeRanges` flag is §4.3.1's "unicode ranges allowed"; only the
`unicode-range` descriptor re-tokenization of §5.5.11 sets it.

Loops take a `fuel` argument bounded by the input length. Every iteration of
every loop consumes at least one code point, so the bound is never reached on
any input; `DiagnosticKind.fuelExhausted` would report it.
-/

@[expose] public section

namespace Silmaril.Formats.Css.Tokenizer

/-! ## Code point classes (§4.2) -/

def isDigit (c : Char) : Bool := '0' ≤ c && c ≤ '9'

def isHexDigit (c : Char) : Bool :=
  isDigit c || ('A' ≤ c && c ≤ 'F') || ('a' ≤ c && c ≤ 'f')

def isLetter (c : Char) : Bool := ('A' ≤ c && c ≤ 'Z') || ('a' ≤ c && c ≤ 'z')

/-- §4.2 non-ASCII ident code point. -/
def isNonAsciiIdent (c : Char) : Bool :=
  let n := c.toNat
  n == 0xB7 || (0xC0 ≤ n && n ≤ 0xD6) || (0xD8 ≤ n && n ≤ 0xF6) || (0xF8 ≤ n && n ≤ 0x37D) ||
  (0x37F ≤ n && n ≤ 0x1FFF) || n == 0x200C || n == 0x200D || n == 0x203F || n == 0x2040 ||
  (0x2070 ≤ n && n ≤ 0x218F) || (0x2C00 ≤ n && n ≤ 0x2FEF) || (0x3001 ≤ n && n ≤ 0xD7FF) ||
  (0xF900 ≤ n && n ≤ 0xFDCF) || (0xFDF0 ≤ n && n ≤ 0xFFFD) || 0x10000 ≤ n

def isIdentStart (c : Char) : Bool := isLetter c || isNonAsciiIdent c || c == '_'

def isIdentChar (c : Char) : Bool := isIdentStart c || isDigit c || c == '-'

def isNonPrintable (c : Char) : Bool :=
  let n := c.toNat
  n ≤ 0x08 || n == 0x0B || (0x0E ≤ n && n ≤ 0x1F) || n == 0x7F

def isNewline (c : Char) : Bool := c == '\n'

def isWhitespace (c : Char) : Bool := c == '\n' || c == '\t' || c == ' '

/-! ## Checks (§4.3.8–§4.3.11). `none` is the EOF code point. -/

/-- §4.3.8 Check if two code points are a valid escape. -/
def validEscape : Option Char → Option Char → Bool
  | some '\\', some c => !isNewline c
  | some '\\', none => true
  | _, _ => false

/-- §4.3.9 Check if three code points would start an ident sequence. -/
def startsIdent (a b c : Option Char) : Bool :=
  match a with
  | some '-' => (b.any isIdentStart) || b == some '-' || validEscape b c
  | some '\\' => validEscape a b
  | some x => isIdentStart x
  | none => false

/-- §4.3.10 Check if three code points would start a number. -/
def startsNumber (a b c : Option Char) : Bool :=
  match a with
  | some '+' | some '-' => b.any isDigit || (b == some '.' && c.any isDigit)
  | some '.' => b.any isDigit
  | some x => isDigit x
  | none => false

/-- §4.3.11 Check if three code points would start a unicode-range. -/
def startsUnicodeRange (a b c : Option Char) : Bool :=
  (a == some 'U' || a == some 'u') && b == some '+' && (c == some '?' || c.any isHexDigit)

/-- The first three code points of a stream. -/
def peek3 (s : List Char) : Option Char × Option Char × Option Char := (s[0]?, s[1]?, s[2]?)

/-! ## Consumers (§4.3.2–§4.3.15)

Each consumer returns its result, the rest of the stream and the parse errors
it met, in order. -/

/-- At most `n` leading hex digits. -/
def takeHex : Nat → List Char → List Char
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, c :: cs => if isHexDigit c then c :: takeHex n cs else []

def hexValue (ds : List Char) : Nat :=
  ds.foldl (fun acc d =>
    acc * 16 + if isDigit d then d.toNat - '0'.toNat
      else if 'a' ≤ d then d.toNat - 'a'.toNat + 10 else d.toNat - 'A'.toNat + 10) 0

def decimalValue (ds : List Char) : Nat := ds.foldl (fun acc d => acc * 10 + (d.toNat - '0'.toNat)) 0

/-- §4.3.7 Consume an escaped code point; the `\` has been consumed. -/
def consumeEscape (s : List Char) : Char × List Char × List DiagnosticKind :=
  match s with
  | [] => ('�', [], [.eofInEscape])
  | c :: cs =>
      if isHexDigit c then
        let more := takeHex 5 cs
        let rest := cs.drop more.length
        let rest := match rest with
          | w :: r => if isWhitespace w then r else rest
          | [] => []
        let v := hexValue (c :: more)
        let out := if v == 0 || (0xD800 ≤ v && v ≤ 0xDFFF) || v > 0x10FFFF then '�' else Char.ofNat v
        (out, rest, [])
      else (c, cs, [])

/-- §4.3.2 Consume comments: everything up to and including `*/`, or to EOF. -/
def skipCommentBody : List Char → Option (List Char)
  | '*' :: '/' :: rest => some rest
  | _ :: rest => skipCommentBody rest
  | [] => none

/-- §4.3.2 Consume comments, repeatedly. -/
def consumeComments : Nat → List Char → List Char × List DiagnosticKind
  | 0, s => (s, [.fuelExhausted])
  | fuel + 1, '/' :: '*' :: rest =>
      match skipCommentBody rest with
      | some rest => consumeComments fuel rest
      | none => ([], [.eofInComment])
  | _ + 1, s => (s, [])

/-- §4.3.12 Consume an ident sequence. -/
def consumeIdentSequence : Nat → List Char → List Char × List Char × List DiagnosticKind
  | 0, s => ([], s, [.fuelExhausted])
  | fuel + 1, c :: cs =>
      if isIdentChar c then
        let (name, rest, errs) := consumeIdentSequence fuel cs
        (c :: name, rest, errs)
      else if validEscape (some c) cs.head? then
        let (e, afterEscape, errs₁) := consumeEscape cs
        let (name, rest, errs₂) := consumeIdentSequence fuel afterEscape
        (e :: name, rest, errs₁ ++ errs₂)
      else ([], c :: cs, [])
  | _ + 1, [] => ([], [], [])

/-- §4.3.13 Consume a number. -/
def consumeNumber (s : List Char) : Numeric × NumType × List Char :=
  let (sign, s) : Option Sign × List Char := match s with
    | '+' :: r => (some .plus, r)
    | '-' :: r => (some .minus, r)
    | _ => (none, s)
  let intDigits := s.takeWhile isDigit
  let s := s.drop intDigits.length
  let (fracDigits, isFrac, s) : List Char × Bool × List Char := match s with
    | '.' :: d :: r =>
        if isDigit d then
          let ds := (d :: r).takeWhile isDigit
          (ds, true, (d :: r).drop ds.length)
        else ([], false, s)
    | _ => ([], false, s)
  let expParse : Option (Int × List Char) := match s with
    | e :: r =>
        if e == 'e' || e == 'E' then
          match r with
          | sg :: d :: r' =>
              if (sg == '+' || sg == '-') && isDigit d then
                let ds := (d :: r').takeWhile isDigit
                let v : Int := decimalValue ds
                some (if sg == '-' then -v else v, (d :: r').drop ds.length)
              else if isDigit sg then
                let ds := (sg :: d :: r').takeWhile isDigit
                some (decimalValue ds, (sg :: d :: r').drop ds.length)
              else none
          | [d] => if isDigit d then some (decimalValue [d], []) else none
          | [] => none
        else none
    | [] => none
  let (exp, isExp, s) := match expParse with
    | some (v, r) => (v, true, r)
    | none => ((0 : Int), false, s)
  let numeric : Numeric :=
    { sign, significand := decimalValue (intDigits ++ fracDigits),
      exponent := exp - fracDigits.length }
  (numeric, if isFrac || isExp then .number else .integer, s)

/-- §4.3.3 Consume a numeric token. -/
def consumeNumeric (fuel : Nat) (s : List Char) : Token × List Char × List DiagnosticKind :=
  let (n, type, s) := consumeNumber s
  let (a, b, c) := peek3 s
  if startsIdent a b c then
    let (unit, rest, errs) := consumeIdentSequence fuel s
    (.dimension n type (String.ofList unit), rest, errs)
  else match s with
    | '%' :: rest => (.percentage n, rest, [])
    | _ => (.number n type, s, [])

/-- §4.3.15 Consume the remnants of a bad url. -/
def consumeBadUrlRemnants : Nat → List Char → List Char × List DiagnosticKind
  | 0, s => (s, [.fuelExhausted])
  | _ + 1, [] => ([], [])
  | _ + 1, ')' :: rest => (rest, [])
  | fuel + 1, c :: rest =>
      if validEscape (some c) rest.head? then
        let (_, rest, errs₁) := consumeEscape rest
        let (rest, errs₂) := consumeBadUrlRemnants fuel rest
        (rest, errs₁ ++ errs₂)
      else consumeBadUrlRemnants fuel rest

/-- §4.3.6 Consume a url token; `url(` and the whitespace after it are consumed. -/
def consumeUrl : Nat → List Char → List Char → Token × List Char × List DiagnosticKind
  | 0, _, s => (.badUrl, s, [.fuelExhausted])
  | _ + 1, acc, [] => (.url (String.ofList acc.reverse), [], [.eofInUrl])
  | _ + 1, acc, ')' :: rest => (.url (String.ofList acc.reverse), rest, [])
  | fuel + 1, acc, c :: rest =>
      if isWhitespace c then
        match rest.dropWhile isWhitespace with
        | ')' :: rest => (.url (String.ofList acc.reverse), rest, [])
        | [] => (.url (String.ofList acc.reverse), [], [.eofInUrl])
        | rest =>
            let (rest, errs) := consumeBadUrlRemnants fuel rest
            (.badUrl, rest, errs)
      else if c == '"' || c == '\'' || c == '(' || isNonPrintable c then
        let (rest, errs) := consumeBadUrlRemnants fuel rest
        (.badUrl, rest, .badUrl :: errs)
      else if c == '\\' then
        if validEscape (some c) rest.head? then
          let (e, rest, errs₁) := consumeEscape rest
          let (tok, rest, errs₂) := consumeUrl fuel (e :: acc) rest
          (tok, rest, errs₁ ++ errs₂)
        else
          let (rest, errs) := consumeBadUrlRemnants fuel rest
          (.badUrl, rest, .badUrl :: errs)
      else consumeUrl fuel (c :: acc) rest

/-- §4.3.4 Consume an ident-like token. -/
def consumeIdentLike (fuel : Nat) (s : List Char) : Token × List Char × List DiagnosticKind :=
  let (name, s, errs₁) := consumeIdentSequence fuel s
  let nameStr := String.ofList name
  match s with
  | '(' :: rest =>
      if (name.map Char.toLower) == ['u', 'r', 'l'] then
        -- While the next two input code points are whitespace, consume the next one.
        let rec dropPairs : List Char → List Char
          | a :: b :: r => if isWhitespace a && isWhitespace b then dropPairs (b :: r) else a :: b :: r
          | r => r
        let rest := dropPairs rest
        let quoted := match rest with
          | q :: _ => q == '"' || q == '\'' ||
              (isWhitespace q && match rest with
                | _ :: q' :: _ => q' == '"' || q' == '\''
                | _ => false)
          | [] => false
        if quoted then (.function nameStr, rest, errs₁)
        else
          let (tok, rest, errs₂) := consumeUrl fuel [] (rest.dropWhile isWhitespace)
          (tok, rest, errs₁ ++ errs₂)
      else (.function nameStr, rest, errs₁)
  | _ => (.ident nameStr, s, errs₁)

/-- §4.3.5 Consume a string token ending with `ending`; the opening quote has
    been consumed. -/
def consumeString (ending : Char) : Nat → List Char → List Char → Token × List Char × List DiagnosticKind
  | 0, _, s => (.badString, s, [.fuelExhausted])
  | _ + 1, acc, [] => (.string (String.ofList acc.reverse), [], [.eofInString])
  | fuel + 1, acc, c :: rest =>
      if c == ending then (.string (String.ofList acc.reverse), rest, [])
      else if isNewline c then (.badString, c :: rest, [.newlineInString])
      else if c == '\\' then
        match rest with
        | [] => consumeString ending fuel acc []
        | '\n' :: rest => consumeString ending fuel acc rest
        | rest =>
            let (e, rest, errs₁) := consumeEscape rest
            let (tok, rest, errs₂) := consumeString ending fuel (e :: acc) rest
            (tok, rest, errs₁ ++ errs₂)
      else consumeString ending fuel (c :: acc) rest

/-- §4.3.14 Consume a unicode-range token; the stream starts with a unicode-range. -/
def consumeUnicodeRange (s : List Char) : Token × List Char :=
  let s := s.drop 2
  let hex := takeHex 6 s
  let s := s.drop hex.length
  let qs := (s.takeWhile (· == '?')).take (6 - hex.length)
  let s := s.drop qs.length
  if !qs.isEmpty then
    (.unicodeRange (hexValue (hex ++ qs.map fun _ => '0')) (hexValue (hex ++ qs.map fun _ => 'F')), s)
  else
    let start := hexValue hex
    match s with
    | '-' :: h :: rest =>
        if isHexDigit h then
          let hex₂ := takeHex 6 (h :: rest)
          (.unicodeRange start (hexValue hex₂), (h :: rest).drop hex₂.length)
        else (.unicodeRange start start, s)
    | _ => (.unicodeRange start start, s)

/-- §4.3.1 Consume a token, after comments have been consumed and when the
    stream is not at EOF. -/
def consumeToken (unicodeRanges : Bool) (fuel : Nat) : Char → List Char →
    Token × List Char × List DiagnosticKind
  | c, r =>
    let (r0, r1, r2) := peek3 r
    if isWhitespace c then (.whitespace, r.dropWhile isWhitespace, [])
    else match c with
    | '"' => consumeString '"' fuel [] r
    | '#' =>
        if r0.any isIdentChar || validEscape r0 r1 then
          let type := if startsIdent r0 r1 r2 then HashType.id else .unrestricted
          let (v, rest, errs) := consumeIdentSequence fuel r
          (.hash (String.ofList v) type, rest, errs)
        else (.delim c, r, [])
    | '\'' => consumeString '\'' fuel [] r
    | '(' => (.openParen, r, [])
    | ')' => (.closeParen, r, [])
    | '+' => if startsNumber (some c) r0 r1 then consumeNumeric fuel (c :: r) else (.delim c, r, [])
    | ',' => (.comma, r, [])
    | '-' =>
        if startsNumber (some c) r0 r1 then consumeNumeric fuel (c :: r)
        else if r0 == some '-' && r1 == some '>' then (.cdc, r.drop 2, [])
        else if startsIdent (some c) r0 r1 then consumeIdentLike fuel (c :: r)
        else (.delim c, r, [])
    | '.' => if startsNumber (some c) r0 r1 then consumeNumeric fuel (c :: r) else (.delim c, r, [])
    | ':' => (.colon, r, [])
    | ';' => (.semicolon, r, [])
    | '<' =>
        if r0 == some '!' && r1 == some '-' && r2 == some '-' then (.cdo, r.drop 3, [])
        else (.delim c, r, [])
    | '@' =>
        if startsIdent r0 r1 r2 then
          let (v, rest, errs) := consumeIdentSequence fuel r
          (.atKeyword (String.ofList v), rest, errs)
        else (.delim c, r, [])
    | '[' => (.openBracket, r, [])
    | '\\' =>
        if validEscape (some c) r0 then consumeIdentLike fuel (c :: r)
        else (.delim c, r, [.invalidEscape])
    | ']' => (.closeBracket, r, [])
    | '{' => (.openBrace, r, [])
    | '}' => (.closeBrace, r, [])
    | _ =>
        if isDigit c then consumeNumeric fuel (c :: r)
        else if unicodeRanges && startsUnicodeRange (some c) r0 r1 then
          let (tok, rest) := consumeUnicodeRange (c :: r)
          (tok, rest, [])
        else if isIdentStart c then consumeIdentLike fuel (c :: r)
        else (.delim c, r, [])

/-- The result of tokenization: located tokens and diagnostics, both in source order. -/
structure Result where
  tokens : List Located
  diagnostics : List Diagnostic
  deriving Repr, Inhabited

def tokenizeGo (unicodeRanges : Bool) (total : Nat) :
    Nat → List Char → Array Located → Array Diagnostic → Result
  | 0, _, toks, diags =>
      ⟨toks.toList, (diags.push ⟨.fuelExhausted, total⟩).toList⟩
  | fuel + 1, s, toks, diags =>
      let commentStart := total - s.length
      let (s, cerrs) := consumeComments (s.length + 1) s
      let diags := diags ++ (cerrs.map fun k => ⟨k, commentStart⟩).toArray
      match s with
      | [] => ⟨toks.toList, diags.toList⟩
      | c :: r =>
          let start := total - s.length
          let (tok, rest, errs) := consumeToken unicodeRanges (s.length + 1) c r
          let stop := total - rest.length
          let diags := diags ++ (errs.map fun k => ⟨k, start⟩).toArray
          if rest.length < s.length then
            tokenizeGo unicodeRanges total fuel rest (toks.push ⟨tok, ⟨start, stop⟩⟩) diags
          else ⟨(toks.push ⟨tok, ⟨start, stop⟩⟩).toList, (diags.push ⟨.fuelExhausted, start⟩).toList⟩

/-- §4 Tokenize a stream of filtered code points. A diagnostic's offset is the
    start of the token or comment in which the parse error occurred. -/
def tokenize (input : List Char) (unicodeRanges : Bool := false) : Result :=
  tokenizeGo unicodeRanges input.length (input.length + 1) input #[] #[]

end Silmaril.Formats.Css.Tokenizer
