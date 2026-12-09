module

public import Silmaril.Semantics.Accept.LinearRegex.Defs
public import Silmaril.Languages.Starlark.Functions.Arguments.Defs
public import Silmaril.Languages.Starlark.Lists.Iteration.Codepoints.Defs

/-! # Bounded pinned-Go `matches(pattern, str)`

Accepted syntax: concatenated Unicode literals, dot (except LF), escaped
ASCII punctuation and `\a\f\n\r\t\v`, with optional `*`, `+`, `?` and their
lazy forms. An unescaped `^` may start the pattern and `$` may end it. The
boolean result ignores capture selection and greediness. Empty patterns are
allowed. There is no regex callback and no unrestricted regexp compiler.
-/

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Builtins.Matches

open Lists Lists.Iteration
open Silmaril.Accept.LinearRegex (Count Piece)

structure Pattern where
  first : Bool
  last : Bool
  pieces : List (Piece Char)

def Pattern.search (p : Pattern) (input : List Char) : Bool :=
  Accept.LinearRegex.search p.first p.last p.pieces input

/-- With the two ceilings, the suffix table visits no more than
`(patternByteLimit + 1) * (subjectByteLimit + 1)` cells. -/
def patternByteLimit : Nat := 256
def subjectByteLimit : Nat := 4096

def repeat? : Char → Option Count
  | '*' => some .star
  | '+' => some .plus
  | '?' => some .optional
  | _ => none

def isRepeat (c : Char) : Bool := (repeat? c).isSome

/-- Unknown ASCII letter/digit escapes are syntax errors unless the token
can start an out-of-fragment Go escape. Non-ASCII escapes are left out. -/
def escape (c : Char) : Except Error Char :=
  match c with
  | 'a' => .ok '\x07'
  | 'f' => .ok '\x0c'
  | 'n' => .ok '\n'
  | 'r' => .ok '\r'
  | 't' => .ok '\t'
  | 'v' => .ok '\x0b'
  | c =>
    if c.toNat ≥ 128 || "AbBdDsSwWzQpPx01234567".contains c then .error (.regexUnsupported c)
    else if c.isAlphanum then .error (.regexInvalid .escape)
    else .ok c

/-- Parse a concatenation. Fuel is derived from the size of the original
character list; exhausting it is not a regex syntax fault. -/
def parseBody : Nat → List Char → List (Piece Char) → Except Error (Bool × List (Piece Char))
  | _, [], acc => .ok (false, acc.reverse)
  | _, ['$'], acc => .ok (true, acc.reverse)
  | 0, _ :: _, _ => .error .regexParserBudget
  | fuel + 1, c :: cs, acc => do
    let (test, tail) ←
      if c == '\\' then
        match cs with
        | [] => .error (.regexInvalid .trailingBackslash)
        | d :: tail => do
          let lit ← escape d
          pure ((· == lit), tail)
      else if c == '.' then .ok ((· != '\n'), cs)
      else if isRepeat c then .error (.regexInvalid .missingRepeat)
      else if "^$()[]{}|".contains c then .error (.regexUnsupported c)
      else .ok ((· == c), cs)
    match tail with
    | q :: more =>
      match repeat? q with
      | none => parseBody fuel tail (⟨test, .one⟩ :: acc)
      | some count =>
        let rest := if more.head? == some '?' then more.drop 1 else more
        if rest.head?.any isRepeat then .error (.regexInvalid .nestedRepeat)
        else parseBody fuel rest (⟨test, count⟩ :: acc)
    | [] => parseBody fuel [] (⟨test, .one⟩ :: acc)

def parse (pattern : Array UInt8) : Except Error Pattern := do
  if pattern.size > patternByteLimit then throw (.regexByteLimit .pattern pattern.size)
  let some source := String.fromUTF8? ⟨pattern⟩ | throw (.regexInvalid .utf8)
  let cs := source.toList
  let first := cs.head? == some '^'
  let body := if first then cs.drop 1 else cs
  -- Go allows repeating a bare assertion; this fragment does not.
  if first then
    if let some c := body.head? then
      if isRepeat c then throw (.regexUnsupported c)
  let (last, pieces) ← parseBody body.length body []
  return ⟨first, last, pieces⟩

/-- As in Go regexp's input cursor, malformed UTF-8 consumes one byte and
supplies U+FFFD. NUL is a rune, not a terminator. -/
def subjectRunes (cursor : RuneCursor) (reversed : List Char := []) : List Char :=
  match _step : cursor.advance with
  | none => reversed.reverse
  | some (c, rest) => subjectRunes rest (c :: reversed)
termination_by cursor.bytesLeft
decreasing_by exact cursor.advance_decreases _step

def prepare (pattern subject : Array UInt8) : Except Error (Pattern × List Char) := do
  let parsed ← parse pattern
  if subject.size > subjectByteLimit then throw (.regexByteLimit .str subject.size)
  return (parsed, subjectRunes ⟨⟨subject⟩, 0⟩)

def text (parameter : MatchesParameter) (keyword : Bool) (v : Lists.Value) : Except Error (Array UInt8) :=
  match v.stringBytes? with
  | some bytes => .ok bytes
  | none => .error (.matchesType parameter keyword v)

def keywords (pattern str : Option (Array UInt8)) : List (String × Lists.Value) →
    Except Error (Array UInt8 × Array UInt8)
  | [] => match pattern, str with
    | none, _ => .error (.matchesMissing .pattern)
    | _, none => .error (.matchesMissing .str)
    | some p, some s => .ok (p, s)
  | (name, value) :: rest =>
    if name == "pattern" then
      if pattern.isSome then .error (.matchesDuplicate .pattern)
      else do keywords (some (← text .pattern true value)) str rest
    else if name == "str" then
      if str.isSome then .error (.matchesDuplicate .str)
      else do keywords pattern (some (← text .str true value)) rest
    else .error (.matchesKeyword name)

/-- Expanded positional overflow, positional types, the reached keyword
entries left to right, and only then requiredness and regexp compilation. -/
def unpack (actual : Actual) : Except Error (Array UInt8 × Array UInt8) :=
  match actual.positional with
  | [] => keywords none none actual.keywords
  | [p] => do keywords (some (← text .pattern false p)) none actual.keywords
  | [p, s] => do
    let p ← text .pattern false p
    let s ← text .str false s
    keywords (some p) (some s) actual.keywords
  | values => .error (.builtinArity (.host .matches) 2 2 values.length)

def result (actual : Actual) : Except Error Lists.Value := do
  let (pattern, str) ← unpack actual
  let (parsed, chars) ← prepare pattern str
  return .scalar (.bool (parsed.search chars))

def call (actual : Actual) : Meaning Lists.Value := fromExcept (result actual)

end Silmaril.Languages.Starlark.Functions.Builtins.Matches
