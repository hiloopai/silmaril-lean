module

public import Silmaril.Languages.Starlark.Frontend.Identifier.Defs
public meta import Silmaril.Languages.Starlark.Frontend.Identifier.Defs
public meta import Silmaril.Languages.Starlark.Frontend.Lexer.Quoted.Bytes.Defs
public meta import Silmaril.Languages.Starlark.Frontend.Lexer.Indentation.Defs
public import Silmaril.Languages.Starlark.Frontend.Lexer.Quoted.Bytes.Defs
public import Silmaril.Languages.Starlark.Frontend.Lexer.Indentation.Defs
import Silmaril.Languages.Starlark.Binary64.Arithmetic.Defs
import Silmaril.Languages.Starlark.IntegerText.Defs
import Silmaril.Numeric.DecimalText

/-! UTF-8 source positions, diagnostics and tokens for the scalar Starlark frontend. -/

public section

namespace Silmaril.Languages.Starlark.Frontend

/-- Zero-based byte offset and one-based line and Unicode scalar column. -/
structure Position where
  byte : Nat := 0
  line : Nat := 1
  column : Nat := 1
  deriving DecidableEq, Repr, Inhabited

/-- A half-open range in the original input. -/
structure Span where
  start : Position
  stop : Position
  deriving DecidableEq, Repr, Inhabited

inductive Feature where
  | nonAsciiName
  | quotedLiteral
  | compoundStatement | loadStatement | lateLoad | functionControl
  | inlineSuite | parameters | functionFile
  | augmentedAssignment | spreadKey
  | tuple | collection | lambda | call | callArguments | subscript | attribute | operator
  | comprehensionPosition | fieldStore
  deriving DecidableEq, Repr

inductive CallOrderError where
  | positionalAfterNamed | argumentAfterStar | argumentAfterStarStar
  | repeatedStar | repeatedStarStar
  deriving DecidableEq, Repr

inductive DiagnosticKind where
  | invalidUtf8
  | invalidCharacter (c : Char)
  | invalidInteger | invalidFloat | unterminatedQuote
  | invalidQuotedEscape (error : Quoted.EscapeError)
  | unexpectedIndent | expectedIndentedSuite | tabIndent
  | mismatchedDedent (width : Nat)
  | unexpectedCloser (found : String)
  | mismatchedCloser (expected found : String)
  | unclosedDelimiter (expected : String)
  | topLevelIf | topLevelReturn | loadInFunction | duplicateParameter (name : String)
  | invalidImportName (name : String)
  | reservedWord (word : String)
  | expected (description : String)
  | chainedComparison | invalidAssignmentTarget
  | callOrder (error : CallOrderError)
  | unsupported (feature : Feature)
  | exhausted
  deriving DecidableEq, Repr

structure Diagnostic where
  kind : DiagnosticKind
  span : Span
  deriving DecidableEq, Repr

inductive TokenKind where
  | name (text : String)
  | integer (value : Nat)
  | float (bits : UInt64)
  /-- Unescaped text for load operands and mapping spread keys. -/
  | plainString (value : String)
  /-- An ordinary string expression from the checked quoted decoder. -/
  | decodedString (value : String)
  | decodedBytes (payload : Array UInt8)
  | keyword (text : String)
  | symbol (text : String)
  | newline | indent | outdent | eof
  | outside (feature : Feature)
  deriving DecidableEq, Repr, Inhabited

structure Token where
  kind : TokenKind
  span : Span
  deriving DecidableEq, Repr, Inhabited

@[expose] def isNewline (c : Char) : Bool := c == '\n' || c == '\r'

@[expose] def Position.advance (p : Position) (c : Char) (width : Nat := c.utf8Size) : Position :=
  if isNewline c then ⟨p.byte + width, p.line + 1, 1⟩
  else ⟨p.byte + width, p.line, p.column + 1⟩

/-- Physical source cursor: a CRLF counts as two bytes but one line break. -/
structure Cursor where
  rest : List Char
  pos : Position := {}

@[expose] def Cursor.pop (s : Cursor) : Cursor :=
  match s.rest with
  | '\r' :: '\n' :: rest => ⟨rest, s.pos.advance '\r' 2⟩
  | c :: rest => ⟨rest, s.pos.advance c⟩
  | [] => s

@[expose] def Cursor.popN (s : Cursor) (n : Nat) : Cursor :=
  match n with
  | 0 => s
  | n + 1 => s.pop.popN n

-- Used only for runs that contain no line breaks.
private def takeRun (test : Char → Bool) (pos : Position) (text : String) :
    List Char → String × Cursor
  | c :: cs =>
    if test c then takeRun test (pos.advance c) (text.push c) cs
    else (text, ⟨c :: cs, pos⟩)
  | [] => (text, ⟨[], pos⟩)

private def Cursor.take (s : Cursor) (test : Char → Bool) : String × Cursor :=
  takeRun test s.pos "" s.rest

private def skipLine (pos : Position) : List Char → Cursor
  | c :: cs => if isNewline c then ⟨c :: cs, pos⟩ else skipLine (pos.advance c) cs
  | [] => ⟨[], pos⟩

private def containsPrefix (s : Cursor) (p : String) : Bool := p.toList.isPrefixOf s.rest

private def failAt {α : Type} (kind : DiagnosticKind) (start stop : Position) :
    Except Diagnostic α := .error ⟨kind, ⟨start, stop⟩⟩

private def nameStart (c : Char) : Bool := asciiNameStart c || c.toNat ≥ 128

private def word (profile : IdentifierProfile) (s : Cursor) : Except Diagnostic (TokenKind × Cursor) := do
  let (name, next) := s.take (fun c => nameStart c || c.isDigit)
  if profile.reserves name then
    failAt (.reservedWord name) s.pos next.pos
  else if identifierKeywords.contains name then
    return (.keyword name, next)
  else if name.toList.any (fun c => c.toNat ≥ 128) then
    return (.outside .nonAsciiName, next)
  else
    return (.name name, next)

private def digitValue (c : Char) : Nat := min 16 (IntegerText.digitCode c)

private def decimal (start : Position) (whole fraction : String) (rest : Cursor) :
    Except Diagnostic (TokenKind × Cursor) := do
  let (exponent, next) ← if rest.rest.head?.any (fun c => c == 'e' || c == 'E') then do
    let afterE := rest.pop
    let exponentStart :=
      if afterE.rest.head?.any (fun c => c == '+' || c == '-') then afterE.pop else afterE
    let (exponent, next) := exponentStart.take Char.isDigit
    if exponent.isEmpty then return ← failAt .invalidFloat start next.pos
    let magnitude : Int := Numeric.DecimalText.digitsValue exponent.toList
    pure ((if afterE.rest.head? == some '-' then -magnitude else magnitude), next)
    else pure (0, rest)
  let coefficient := Numeric.DecimalText.digitsValue (whole.toList ++ fraction.toList)
  let some bits := Binary64.decimalToFinite? coefficient (exponent - (fraction.length : Int))
    | failAt .invalidFloat start next.pos
  return (.float bits, next)

private def number (s : Cursor) : Except Diagnostic (TokenKind × Cursor) := do
  match s.rest with
  | '0' :: radix :: _ =>
    if ['x', 'X', 'o', 'O', 'b', 'B'].contains radix then
      let base := if radix == 'x' || radix == 'X' then 16 else 8
      let (digits, next) := (s.popN 2).take (fun c => nameStart c || c.isDigit)
      if radix == 'b' || radix == 'B' || digits.isEmpty ||
          digits.toList.any (fun c => digitValue c ≥ base) then
        return ← failAt .invalidInteger s.pos next.pos
      return (.integer (digits.toList.foldl (fun n c => n * base + digitValue c) 0), next)
  | _ => pure ()
  let (digits, afterDigits) := s.take Char.isDigit
  if afterDigits.rest.head? == some '.' then
    let (fraction, afterFraction) := afterDigits.pop.take Char.isDigit
    decimal s.pos digits fraction afterFraction
  else if afterDigits.rest.head?.any (fun c => c == 'e' || c == 'E') then
    decimal s.pos digits "" afterDigits
  else if digits.length > 1 && digits.startsWith "0" then
    failAt .invalidInteger s.pos afterDigits.pos
  else
    return (.integer (digits.toList.foldl (fun n c => n * 10 + digitValue c) 0), afterDigits)

private def quotePrefix (s : Cursor) : Nat :=
  let isQuote (c : Char) := c == '\'' || c == '"'
  match s.rest with
  | a :: b :: c :: _ =>
    if (a == 'r' && b == 'b') && isQuote c then 2
    else if (a == 'r' || a == 'b') && isQuote b then 1 else 0
  | a :: b :: _ => if (a == 'r' || a == 'b') && isQuote b then 1 else 0
  | _ => 0

/-- Delimit first. Even a bad escape cannot mask the absence of a closing
quote. Normalize physical newlines only where they may occur: after a slash. -/
private def singleQuoteBody (start : Position) (quote : Char) :
    Nat → Cursor → List Char → Except Diagnostic (List Char × Cursor)
  | 0, s, _ => failAt .exhausted s.pos s.pos
  | fuel + 1, s, reversed =>
    match s.rest with
    | [] => failAt .unterminatedQuote start s.pos
    | c :: _ =>
      if c == quote then .ok (reversed.reverse, s.pop)
      else if isNewline c then failAt .unterminatedQuote start s.pos
      else if c == '\\' then
        let after := s.pop
        match after.rest with
        | [] => failAt .unterminatedQuote start after.pos
        | escaped :: _ =>
          let normalized := if isNewline escaped then '\n' else escaped
          singleQuoteBody start quote fuel after.pop (normalized :: '\\' :: reversed)
      else singleQuoteBody start quote fuel s.pop (c :: reversed)

/-- A delimiter is three consecutive unescaped copies of the opening quote. -/
@[expose] def Cursor.startsTriple (s : Cursor) (quote : Char) : Bool :=
  match s.rest with
  | a :: b :: c :: _ => a == quote && b == quote && c == quote
  | _ => false

/-- The value of the next physical source unit. Pair with `Cursor.pop` to
normalize CRLF and CR without discarding their original byte widths. -/
@[expose] def Cursor.quotedChar (c : Char) : Char := if isNewline c then '\n' else c

/-- Scan after the opening triple delimiter. Store normalized body characters
in reverse order and stop at the first unescaped triple close. No escape is
interpreted yet, so even a malformed escape cannot mask a missing close. -/
@[expose] def tripleQuoteBody (start : Position) (quote : Char) :
    Nat → Cursor → List Char → Except Diagnostic (List Char × Cursor)
  | 0, s, _ => .error ⟨.exhausted, ⟨s.pos, s.pos⟩⟩
  | fuel + 1, s, reversed =>
    if s.startsTriple quote then .ok (reversed.reverse, s.popN 3)
    else match s.rest with
    | [] => .error ⟨.unterminatedQuote, ⟨start, s.pos⟩⟩
    | c :: _ =>
      if c == '\\' then
        let after := s.pop
        match after.rest with
        | [] => .error ⟨.unterminatedQuote, ⟨start, after.pos⟩⟩
        | escaped :: _ =>
          tripleQuoteBody start quote fuel after.pop (Cursor.quotedChar escaped :: '\\' :: reversed)
      else tripleQuoteBody start quote fuel s.pop (Cursor.quotedChar c :: reversed)

/-- Map the body result to a token, retaining the source span rather than
measuring the decoded string. -/
@[expose] def decodedToken (raw : Bool) (body : List Char) (span : Span) : Except Diagnostic Token :=
  match Quoted.decode raw body with
  | .ok value => .ok ⟨.decodedString value, span⟩
  | .error error => .error ⟨.invalidQuotedEscape error, span⟩

/-- Scan the body and close, then decode. The budget is derived from the
remaining source, not a literal size limit. -/
@[expose] def tripleQuotedToken (raw : Bool) (start : Position) (quote : Char) (fuel : Nat)
    (body : Cursor) : Except Diagnostic (Token × Cursor) := do
  let (text, next) ← tripleQuoteBody start quote fuel body []
  let token ← decodedToken raw text ⟨start, next.pos⟩
  return (token, next)

/-- Preserve the token span including the prefix. For a reached decoding
fault the pin reports the opening quote after the prefix. -/
@[expose] def decodedBytesToken (raw : Bool) (body : List Char) (span : Span) (opening : Position) :
    Except Diagnostic Token :=
  match Quoted.decodeBytes raw body with
  | .ok payload => .ok ⟨.decodedBytes payload, span⟩
  | .error error => .error ⟨.invalidQuotedEscape error, ⟨opening, span.stop⟩⟩

private def quoted (fuel : Nat) (start : Cursor) (prefixLength : Nat) (c : Char) :
    Except Diagnostic (TokenKind × Cursor) := do
  let opener := start.popN prefixLength
  let triple := opener.startsTriple c
  if prefixLength == 0 && !triple then
    let (text, close) := opener.pop.take (fun ch =>
      ch != c && ch != '\\' && ch != '\x00' && !isNewline ch)
    if close.rest.head? == some c then return (.plainString text, close.pop)
  let raw := start.rest.head? == some 'r'
  let binary := prefixLength == 2 || start.rest.head? == some 'b'
  if !binary && triple then
    let (token, next) ← tripleQuotedToken raw start.pos c fuel (opener.popN 3)
    return (token.kind, next)
  let (body, next) ← if triple then tripleQuoteBody start.pos c fuel (opener.popN 3) []
    else singleQuoteBody start.pos c fuel opener.pop []
  let span := ⟨start.pos, next.pos⟩
  let token ← if binary then decodedBytesToken raw body span opener.pos else decodedToken raw body span
  return (token.kind, next)

-- Longest punctuation first. A standalone '!' or '\' is not punctuation.
private def punctuation : List String :=
  ["//=", "<<=", ">>=", "//", "<<", ">>", "**", "==", "!=", "<=", ">=", "+=", "-=", "*=",
   "/=", "%=", "&=", "|=", "^=", "+", "-", "*", "/", "%", "~", "&", "|", "^", ".", ",", "=",
   ";", ":", "(", ")", "[", "]", "{", "}", "<", ">"]

private def scanToken (profile : IdentifierProfile) (fuel : Nat) (s : Cursor) (c : Char) :
    Except Diagnostic (TokenKind × Cursor) := do
  let prefixLength := quotePrefix s
  if c == '\'' || c == '"' then quoted fuel s 0 c
  else if prefixLength != 0 then quoted fuel s prefixLength ((s.popN prefixLength).rest.headD c)
  else if nameStart c then word profile s
  else if c.isDigit then number s
  else if c == '.' && s.rest[1]?.any Char.isDigit then
    let (fraction, next) := s.pop.take Char.isDigit
    decimal s.pos "" fraction next
  else if let some symbol := punctuation.find? (containsPrefix s) then
    return (.symbol symbol, s.popN symbol.length)
  else failAt (.invalidCharacter c) s.pos s.pop.pos

private structure Layout where
  /-- Indentation is checked once per nonblank logical line. -/
  lineStart : Bool := true
  hasCode : Bool := false
  /-- Open levels, deepest first. The base level of zero is implicit. -/
  indents : List Nat := []
  /-- Expected closers, with the spans of their opening delimiters. -/
  delimiters : List (String × Span) := []
  tokens : List Token := []

private def Position.point (p : Position) : Span := ⟨p, p⟩

private def Layout.emit (layout : Layout) (kind : TokenKind) (span : Span) : Layout :=
  { layout with tokens := ⟨kind, span⟩ :: layout.tokens }

-- Pop only levels above the new line's width. The caller checks that the
-- surviving level exists. Width zero also closes all open levels at EOF.
private def popIndents (width : Nat) (point : Span) :
    List Nat → List Token → List Nat × List Token
  | [], tokens => ([], tokens)
  | level :: rest, tokens =>
    if level > width then popIndents width point rest (⟨.outdent, point⟩ :: tokens)
    else (level :: rest, tokens)

private def isSpace (c : Char) : Bool := c == ' ' || c == '\t'

private def startLine (indentation : IndentationProfile) (s : Cursor) (layout : Layout) :
    Except Diagnostic (Cursor × Layout) := do
  let (spaces, next) := s.take isSpace
  let layout := { layout with lineStart := false }
  unless next.rest.head?.any (fun c => c != '#' && !isNewline c) do return (next, layout)
  let some width := Indentation.width indentation spaces.toList | failAt .tabIndent s.pos next.pos
  if width > layout.indents.headD 0 then
    let layout := { layout with indents := width :: layout.indents }
    return (next, layout.emit .indent ⟨s.pos, next.pos⟩)
  let (levels, tokens) := popIndents width next.pos.point layout.indents layout.tokens
  if levels.headD 0 != width then return ← failAt (.mismatchedDedent width) s.pos next.pos
  return (next, { layout with indents := levels, tokens })

private def updateDelimiters (layout : Layout) (kind : TokenKind) (span : Span) :
    Except Diagnostic Layout := do
  match kind with
  | .symbol "(" => return { layout with delimiters := (")", span) :: layout.delimiters }
  | .symbol "[" => return { layout with delimiters := ("]", span) :: layout.delimiters }
  | .symbol "{" => return { layout with delimiters := ("}", span) :: layout.delimiters }
  | .symbol closer =>
    if [")", "]", "}"].contains closer then
      match layout.delimiters with
      | [] => failAt (.unexpectedCloser closer) span.start span.stop
      | (expected, _) :: rest =>
        if closer == expected then return { layout with delimiters := rest }
        else failAt (.mismatchedCloser expected closer) span.start span.stop
    else return layout
  | _ => return layout

private def finish (layout : Layout) (eof : Position) : Except Diagnostic (List Token) := do
  if let (expected, opener) :: _ := layout.delimiters then
    return ← failAt (.unclosedDelimiter expected) opener.start opener.stop
  let point := eof.point
  let layout :=
    if layout.hasCode && !layout.indents.isEmpty then layout.emit .newline point else layout
  let (_, tokens) := popIndents 0 point layout.indents layout.tokens
  return (⟨.eof, point⟩ :: tokens).reverse

private def scan (profile : IdentifierProfile) (indentation : IndentationProfile) :
    Nat → Cursor → Layout → Except Diagnostic (List Token)
  | 0, s, _ => failAt .exhausted s.pos s.pos
  | fuel + 1, s, layout => do
    let start := if layout.lineStart then startLine indentation s layout else .ok (s, layout)
    let (s, layout) ← start
    match s.rest with
    | [] => finish layout s.pos
    | c :: cs =>
      if isNewline c then
        let next := s.pop
        if !layout.delimiters.isEmpty then scan profile indentation fuel next layout
        else
          let layout :=
            if layout.hasCode then layout.emit .newline ⟨s.pos, next.pos⟩ else layout
          scan profile indentation fuel next { layout with lineStart := true, hasCode := false }
      else if c == '#' then
        scan profile indentation fuel (skipLine (s.pos.advance c) cs) layout
      else if isSpace c then
        scan profile indentation fuel (s.take isSpace).2 layout
      else if c == '\\' && cs.head?.any isNewline then
        scan profile indentation fuel s.pop.pop layout
      else
        let (kind, next) ← scanToken profile (fuel + 1) s c
        let span := ⟨s.pos, next.pos⟩
        let layout ← updateDelimiters layout kind span
        scan profile indentation fuel next ({ layout with hasCode := true }.emit kind span)

/-- Lex logical lines with LF, CRLF or CR physical breaks. Blank and comment-only
lines contribute no layout tokens. Raw positions are independent of indentation. -/
def lexWithIndentation (profile : IdentifierProfile) (indentation : IndentationProfile) (source : String) :
    Except Diagnostic (List Token) :=
  let chars := source.toList
  scan profile indentation (chars.length + 1) ⟨chars, {}⟩ {}

/-- Lex with the existing space-only layout rule. -/
def lexWith (profile : IdentifierProfile) (source : String) : Except Diagnostic (List Token) :=
  lexWithIndentation profile .spaceOnly source

def lex (source : String) : Except Diagnostic (List Token) := lexWith .legacy source

-- Locate the first bad sequence on the invalid-input path only.
private def badUtf8 (bytes : ByteArray) : Nat → Position → Diagnostic
  | 0, pos => ⟨.invalidUtf8, ⟨pos, pos⟩⟩
  | fuel + 1, pos =>
    match bytes.utf8DecodeChar? pos.byte with
    | none => ⟨.invalidUtf8, ⟨pos, { pos with byte := pos.byte + 1, column := pos.column + 1 }⟩⟩
    | some c =>
      let width := if c == '\r' && bytes[pos.byte + 1]? == some 10 then 2 else c.utf8Size
      badUtf8 bytes fuel (pos.advance c width)

/-- Lex original file bytes, rejecting malformed UTF-8 before scanning. -/
def lexUtf8WithIndentation (profile : IdentifierProfile) (indentation : IndentationProfile)
    (bytes : ByteArray) : Except Diagnostic (List Token) :=
  match String.fromUTF8? bytes with
  | some text => lexWithIndentation profile indentation text
  | none => .error (badUtf8 bytes bytes.size {})

def lexUtf8With (profile : IdentifierProfile) (bytes : ByteArray) : Except Diagnostic (List Token) :=
  lexUtf8WithIndentation profile .spaceOnly bytes

def lexUtf8 (bytes : ByteArray) : Except Diagnostic (List Token) := lexUtf8With .legacy bytes

end Silmaril.Languages.Starlark.Frontend
