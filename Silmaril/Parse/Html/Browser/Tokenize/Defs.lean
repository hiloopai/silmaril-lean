module

/-!
# Browser HTML tokenization (WHATWG HTML §13.2.5), first stage

This is the tokenizer stage of `Silmaril.Parse.Html.Browser`. It follows the
WHATWG HTML Living Standard, pinned at commit snapshot
<https://html.spec.whatwg.org/commit-snapshots/64e7a7220b68a4eb36b7506272b67b737f7b4de0/>
(§13.2.3.5 "Preprocessing the input stream" and §13.2.5 "Tokenization").

Supported, with the standard's error recovery (parse errors are not reported):

* the data state, tag open, end tag open, tag name and every attribute state:
  ASCII case folding of names, unquoted / single / double quoted / missing values,
  duplicate attributes dropped (first wins), the self-closing flag, end tags whose
  attributes are discarded, and EOF inside a tag dropping the tag;
* `</>` (ignored), `</` at EOF, `<` not followed by a tag (literal text);
* comments, including `<!-->`, `<!--->`, `--!>` and EOF inside a comment, and
  bogus comments (`<!x>`, `</1>`, `<![CDATA[` in HTML content);
* `<!DOCTYPE name>`, a missing name, and trailing junk (bogus DOCTYPE);
* CR and CRLF normalisation to LF, and U+0000 replacement where the standard
  replaces it;
* numeric character references, including the C1 replacement table and the
  U+FFFD cases; named references `&amp;`, `&lt;`, `&gt;`, `&quot;`, `&apos;` and
  `&nbsp;` written with their semicolon; `&` not followed by an ASCII
  alphanumeric or `#` is literal.

Recognised but not modelled; the token stream stops with an `unsupported`
token instead of guessing:

* any other named character reference (deciding it needs the full named
  character reference table, a later stage);
* processing instructions (`<?`);
* DOCTYPE public or system identifiers.

Tokenizer state changes driven by the tree builder (RCDATA, RAWTEXT, script
data, PLAINTEXT, CDATA sections in foreign content) are never needed here: the
tree builder reports every element that would cause one as unsupported before
reading any later token.
-/

@[expose] public section

namespace Silmaril.Parse.Html.Browser

/-- Input this stage recognises but does not model. A browser produces a tree for
every input; an `unsupported` outcome means "outside the implemented subset", not
"invalid HTML". -/
inductive Unsupported where
  /-- Bytes that are not UTF-8; a browser decodes them with U+FFFD replacement. -/
  | encodingReplacement
  /-- A named character reference outside the small decoded subset. -/
  | namedCharacterReference (name : String)
  /-- `<?`: processing-instruction tokenization. -/
  | processingInstruction
  /-- `PUBLIC` or `SYSTEM` identifiers in a DOCTYPE. -/
  | doctypeIdentifier
  /-- An element whose contents the tokenizer reads as RCDATA, RAWTEXT, script
  data or PLAINTEXT: `title`, `textarea`, `style`, `xmp`, `iframe`, `noembed`,
  `noframes`, `noscript`, `script`, `plaintext`. -/
  | rawText (element : String)
  /-- `svg` and `math`: foreign content. -/
  | foreignContent (element : String)
  /-- `table` and the table insertion modes (foster parenting). -/
  | table
  /-- `select` and its content model. -/
  | select
  /-- `template` and template contents. -/
  | template
  /-- `frameset` and the frameset insertion modes. -/
  | frameset
  /-- A fragment context whose parsing does not start in "in body" with the data
  state (tables, `select`, `template`, `html`, `frameset`, raw-text elements) or
  that is not an HTML element. -/
  | fragmentContext (element : String)
  deriving DecidableEq, Repr

/-- A token of §13.2.5. -/
inductive Token where
  | character (c : Char)
  | startTag (name : String) (attributes : List (String × String)) (selfClosing : Bool)
  | endTag (name : String)
  | comment (data : String)
  /-- `none` is a DOCTYPE whose name is missing. -/
  | doctype (name : Option String)
  /-- End of file: the last token of a fully tokenized input. -/
  | endOfFile
  /-- The tokenizer reached input it does not model; no later token follows. -/
  | unsupported (reason : Unsupported)
  /-- The tokenizer's internal step bound ran out (never expected; see `tokenize`). -/
  | exhausted
  deriving DecidableEq, Repr

namespace Tokenize

/-- TAB, LF, FF and SPACE: whitespace after preprocessing (CR is gone). -/
def isWs (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c.toNat == 0x0C

def isAlpha (c : Char) : Bool := ('A' ≤ c && c ≤ 'Z') || ('a' ≤ c && c ≤ 'z')

def isDigit (c : Char) : Bool := '0' ≤ c && c ≤ '9'

def isAlnum (c : Char) : Bool := isAlpha c || isDigit c

def isHexDigit (c : Char) : Bool :=
  isDigit c || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')

def lowerAscii (c : Char) : Char :=
  if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

def replacement : Char := '�'

/-- U+0000 becomes U+FFFD in names, attribute values and comments. -/
def nul (c : Char) : Char := if c.toNat == 0 then replacement else c

/-- Name characters: ASCII lowercase, U+0000 replaced. -/
def nameChar (c : Char) : Char := nul (lowerAscii c)

/-- §13.2.3.5: every CRLF pair and every lone CR becomes LF. -/
def normalizeNewlines : List Char → List Char
  | '\r' :: '\n' :: rest => '\n' :: normalizeNewlines rest
  | '\r' :: rest => '\n' :: normalizeNewlines rest
  | c :: rest => c :: normalizeNewlines rest
  | [] => []

/-! ## Character references (§13.2.5.72–80) -/

/-- The named references decoded in this stage, all written with their semicolon.
None of these names is a proper prefix of another entry ending in `;`, so with
the semicolon present the longest match is the name itself. -/
def namedSubset : List (String × Char) :=
  [("amp", '&'), ("lt", '<'), ("gt", '>'), ("quot", '"'), ("apos", '\''),
   ("nbsp", ' ')]

/-- The numeric character reference end state's table for 0x80–0x9F. -/
def c1Replacement : List (Nat × Nat) :=
  [(0x80, 0x20AC), (0x82, 0x201A), (0x83, 0x0192), (0x84, 0x201E), (0x85, 0x2026),
   (0x86, 0x2020), (0x87, 0x2021), (0x88, 0x02C6), (0x89, 0x2030), (0x8A, 0x0160),
   (0x8B, 0x2039), (0x8C, 0x0152), (0x8E, 0x017D), (0x91, 0x2018), (0x92, 0x2019),
   (0x93, 0x201C), (0x94, 0x201D), (0x95, 0x2022), (0x96, 0x2013), (0x97, 0x2014),
   (0x98, 0x02DC), (0x99, 0x2122), (0x9A, 0x0161), (0x9B, 0x203A), (0x9C, 0x0153),
   (0x9E, 0x017E), (0x9F, 0x0178)]

/-- §13.2.5.80, the numeric character reference end state. -/
def numericValue (n : Nat) : Char :=
  if n == 0 || n > 0x10FFFF || (0xD800 ≤ n && n ≤ 0xDFFF) then replacement
  else match c1Replacement.lookup n with
    | some m => Char.ofNat m
    | none => Char.ofNat n

def digitValue (c : Char) : Nat :=
  if isDigit c then c.toNat - '0'.toNat
  else if 'a' ≤ c && c ≤ 'f' then c.toNat - 'a'.toNat + 10
  else c.toNat - 'A'.toNat + 10

def accumulate (base : Nat) (digits : List Char) : Nat :=
  digits.foldl (fun n c => n * base + digitValue c) 0

/-- The result of reading a character reference after `&`. -/
inductive Reference where
  | chars (value : List Char) (rest : List Char)
  | unsupported (name : String)

/-- §13.2.5.72 onwards, on the input after `&`. -/
def reference (input : List Char) : Reference :=
  match input with
  | '#' :: rest =>
      let (hex, marker, body) := match rest with
        | 'x' :: b => (true, ['x'], b)
        | 'X' :: b => (true, ['X'], b)
        | b => (false, [], b)
      let digits := body.takeWhile (if hex then isHexDigit else isDigit)
      if digits.isEmpty then .chars ('&' :: '#' :: marker) body
      else
        let after := body.drop digits.length
        let after := match after with
          | ';' :: a => a
          | a => a
        .chars [numericValue (accumulate (if hex then 16 else 10) digits)] after
  | c :: _ =>
      if isAlnum c then
        let name := input.takeWhile isAlnum
        match input.drop name.length with
        | ';' :: after =>
            match namedSubset.lookup (String.ofList name) with
            | some value => .chars [value] after
            | none => .unsupported (String.ofList name)
        | _ => .unsupported (String.ofList name)
      else .chars ['&'] input
  | [] => .chars ['&'] []

/-! ## Tags (§13.2.5.6–13.2.5.40) -/

inductive TagState where
  | tagName | beforeAttrName | attrName | afterAttrName | beforeAttrValue
  | valueDouble | valueSingle | valueUnquoted | afterValueQuoted | selfClosingStart

/-- The tag under construction; names and values are reversed character lists. -/
structure TagAcc where
  name : List Char := []
  attributes : List (String × String) := []
  attrName : List Char := []
  attrValue : List Char := []
  pending : Bool := false
  selfClosing : Bool := false

/-- Finish the current attribute: a name already present drops it (first wins). -/
def TagAcc.commit (t : TagAcc) : TagAcc :=
  if !t.pending then t
  else
    let name := String.ofList t.attrName.reverse
    let attributes :=
      if t.attributes.any (·.1 == name) then t.attributes
      else t.attributes ++ [(name, String.ofList t.attrValue.reverse)]
    { t with attributes, attrName := [], attrValue := [], pending := false }

def TagAcc.start (t : TagAcc) : TagAcc := { t.commit with pending := true }

inductive TagResult where
  | emit (token : Token) (rest : List Char)
  /-- EOF inside the tag: the tag is dropped and tokenization ends. -/
  | eof
  | unsupported (reason : Unsupported)
  | exhausted

def TagAcc.token (t : TagAcc) (isEnd : Bool) : Token :=
  let t := t.commit
  let name := String.ofList t.name.reverse
  if isEnd then .endTag name else .startTag name t.attributes t.selfClosing

/-- The tag states. `fuel` bounds reconsumption; `4 * (length + 1)` always suffices. -/
def tag (isEnd : Bool) : Nat → TagState → TagAcc → List Char → TagResult
  | 0, _, _, _ => .exhausted
  | _ + 1, _, _, [] => .eof
  | fuel + 1, st, t, c :: rest =>
    let again := tag isEnd fuel
    match st with
    | .tagName =>
        if isWs c then again .beforeAttrName t rest
        else if c == '/' then again .selfClosingStart t rest
        else if c == '>' then .emit (t.token isEnd) rest
        else again .tagName { t with name := nameChar c :: t.name } rest
    | .beforeAttrName =>
        if isWs c then again .beforeAttrName t rest
        else if c == '/' || c == '>' then again .afterAttrName t (c :: rest)
        else if c == '=' then again .attrName { t.start with attrName := ['='] } rest
        else again .attrName t.start (c :: rest)
    | .attrName =>
        if isWs c || c == '/' || c == '>' then again .afterAttrName t (c :: rest)
        else if c == '=' then again .beforeAttrValue t rest
        else again .attrName { t with attrName := nameChar c :: t.attrName } rest
    | .afterAttrName =>
        if isWs c then again .afterAttrName t rest
        else if c == '/' then again .selfClosingStart t rest
        else if c == '=' then again .beforeAttrValue t rest
        else if c == '>' then .emit (t.token isEnd) rest
        else again .attrName t.start (c :: rest)
    | .beforeAttrValue =>
        if isWs c then again .beforeAttrValue t rest
        else if c == '"' then again .valueDouble t rest
        else if c == '\'' then again .valueSingle t rest
        else if c == '>' then .emit (t.token isEnd) rest
        else again .valueUnquoted t (c :: rest)
    | .valueDouble | .valueSingle =>
        let quote := match st with | .valueDouble => '"' | _ => '\''
        if c == quote then again .afterValueQuoted t rest
        else if c == '&' then
          match reference rest with
          | .chars v r => again st { t with attrValue := v.reverse ++ t.attrValue } r
          | .unsupported n => .unsupported (.namedCharacterReference n)
        else again st { t with attrValue := nul c :: t.attrValue } rest
    | .valueUnquoted =>
        if isWs c then again .beforeAttrName t rest
        else if c == '&' then
          match reference rest with
          | .chars v r => again .valueUnquoted { t with attrValue := v.reverse ++ t.attrValue } r
          | .unsupported n => .unsupported (.namedCharacterReference n)
        else if c == '>' then .emit (t.token isEnd) rest
        else again .valueUnquoted { t with attrValue := nul c :: t.attrValue } rest
    | .afterValueQuoted =>
        if isWs c then again .beforeAttrName t rest
        else if c == '/' then again .selfClosingStart t rest
        else if c == '>' then .emit (t.token isEnd) rest
        else again .beforeAttrName t (c :: rest)
    | .selfClosingStart =>
        if c == '>' then
          let tok := match t.token isEnd with
            | .startTag n a _ => .startTag n a true
            | tok => tok
          .emit tok rest
        else again .beforeAttrName t (c :: rest)

/-! ## Comments and DOCTYPEs (§13.2.5.41–13.2.5.68) -/

/-- Comment data read at EOF drops the `-`, `--` or `--!` of an unfinished
comment end. -/
def stripUnfinishedEnd (data : List Char) : List Char :=
  match data.reverse with
  | '!' :: '-' :: '-' :: r => r.reverse
  | '-' :: '-' :: r => r.reverse
  | '-' :: r => r.reverse
  | _ => data

/-- The comment body after `<!--`, up to `-->` or `--!>`; returns data and rest. -/
def commentBody (input : List Char) : List Char × List Char :=
  match input with
  | '>' :: rest => ([], rest)
  | '-' :: '>' :: rest => ([], rest)
  | _ => scan input []
where
  scan : List Char → List Char → List Char × List Char
    | '-' :: '-' :: '>' :: rest, acc => (acc.reverse, rest)
    | '-' :: '-' :: '!' :: '>' :: rest, acc => (acc.reverse, rest)
    | c :: rest, acc => scan rest (nul c :: acc)
    | [], acc => (stripUnfinishedEnd acc.reverse, [])

/-- A bogus comment: everything up to the next `>`. -/
def bogusComment (input : List Char) : Token × List Char :=
  let data := input.takeWhile (· != '>')
  (.comment (String.ofList (data.map nul)), (input.drop data.length).drop 1)

def startsWithCaseless (word : List Char) (input : List Char) : Bool :=
  word.length ≤ input.length && (input.take word.length).map lowerAscii == word

/-- The DOCTYPE states after the keyword `DOCTYPE`. -/
def doctype (input : List Char) : Token × List Char :=
  let input := match input with
    | c :: rest => if isWs c then rest else c :: rest
    | [] => []
  let input := input.dropWhile isWs
  match input with
  | '>' :: rest => (.doctype none, rest)
  | [] => (.doctype none, [])
  | _ =>
      let raw := input.takeWhile (fun c => !isWs c && c != '>')
      let name := some (String.ofList (raw.map nameChar))
      let after := (input.drop raw.length).dropWhile isWs
      match after with
      | '>' :: rest => (.doctype name, rest)
      | [] => (.doctype name, [])
      | _ =>
          if startsWithCaseless "public".toList after || startsWithCaseless "system".toList after
          then (.unsupported .doctypeIdentifier, [])
          else (.doctype name, (after.dropWhile (· != '>')).drop 1)

/-! ## The data state -/

/-- Tokenize preprocessed input. `fuel` counts data-state steps; each consumes at
least one character, so `length + 1` suffices. Tokens are accumulated reversed. -/
def run : Nat → List Char → List Token → List Token
  | 0, _, acc => (.exhausted :: acc).reverse
  | _ + 1, [], acc => (.endOfFile :: acc).reverse
  | fuel + 1, c :: rest, acc =>
    if c == '&' then
      match reference rest with
      | .chars v r => run fuel r ((v.map .character).reverse ++ acc)
      | .unsupported n => (.unsupported (.namedCharacterReference n) :: acc).reverse
    else if c != '<' then run fuel rest (.character c :: acc)
    else
      let tagFuel := 4 * (rest.length + 1)
      match rest with
      | '!' :: '-' :: '-' :: r =>
          let (data, r) := commentBody r
          run fuel r (.comment (String.ofList data) :: acc)
      | '!' :: r =>
          if startsWithCaseless "doctype".toList r then
            match doctype (r.drop 7) with
            | (.unsupported u, _) => (.unsupported u :: acc).reverse
            | (tok, r) => run fuel r (tok :: acc)
          else
            let (tok, r) := bogusComment r
            run fuel r (tok :: acc)
      | '?' :: _ => (.unsupported .processingInstruction :: acc).reverse
      | '/' :: r =>
          match r with
          | '>' :: r => run fuel r acc
          | [] => (.endOfFile :: .character '/' :: .character '<' :: acc).reverse
          | d :: _ =>
              if isAlpha d then
                match tag true tagFuel .tagName {} r with
                | .emit tok r => run fuel r (tok :: acc)
                | .eof => (.endOfFile :: acc).reverse
                | .unsupported u => (.unsupported u :: acc).reverse
                | .exhausted => (.exhausted :: acc).reverse
              else
                let (tok, r) := bogusComment r
                run fuel r (tok :: acc)
      | d :: _ =>
          if isAlpha d then
            match tag false tagFuel .tagName {} rest with
            | .emit tok r => run fuel r (tok :: acc)
            | .eof => (.endOfFile :: acc).reverse
            | .unsupported u => (.unsupported u :: acc).reverse
            | .exhausted => (.exhausted :: acc).reverse
          else run fuel rest (.character '<' :: acc)
      | [] => (.endOfFile :: .character '<' :: acc).reverse

end Tokenize

/-- Tokenize a string: newline normalisation, then the data state. The list ends
with `endOfFile`, or at the first `unsupported` (or `exhausted`) token. -/
def tokenize (input : String) : List Token :=
  let chars := Tokenize.normalizeNewlines input.toList
  Tokenize.run (chars.length + 1) chars []

end Silmaril.Parse.Html.Browser
