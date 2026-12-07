module

public import Silmaril.Parse.ByteParse.Defs

/-!
# A bounded HTML fragment syntax

This module is a byte-level parser for a deliberately small, syntax-only HTML
fragment grammar. It is intended as a first WebTiles resource adapter. The
grammar follows the ordinary start-tag, end-tag, quoted-attribute, text, and
self-closing forms described by the WHATWG HTML syntax section
(<https://html.spec.whatwg.org/multipage/syntax.html>). It does not model the
HTML tree builder, insertion modes, named character references, scripting,
CSS, SVG integration, or rendering.

Names are ASCII and use the HTML-compatible `A-Z`, `a-z`, `0-9`, `:`, `-`, and
`_` characters after an alphabetic first character. Attribute values must be
quoted. UTF-8 is checked before parsing, so arbitrary bytes cannot be returned
as a structured document. Comments, declarations, processing instructions,
and raw-text elements are outside this first slice and are rejected.
-/

@[expose] public section

namespace Silmaril.Parse.Html

abbrev Bytes := List UInt8

inductive Node where
  | text (value : String)
  | element (name : String) (attributes : List (String × String)) (children : List Node)
  deriving Repr

structure Document where
  children : List Node
  deriving Repr

namespace Internal

def isSpace (c : Char) : Bool :=
  c == ' ' || c.toNat == 0x09 || c.toNat == 0x0A || c.toNat == 0x0C || c.toNat == 0x0D

def isAsciiLetter (c : Char) : Bool :=
  ('A' ≤ c && c ≤ 'Z') || ('a' ≤ c && c ≤ 'z')

def isNameStart (c : Char) : Bool := isAsciiLetter c

def isNameRest (c : Char) : Bool :=
  isAsciiLetter c || ('0' ≤ c && c ≤ '9') || c == ':' || c == '-' || c == '_'

def skipSpace : List Char → List Char
  | c :: cs => if isSpace c then skipSpace cs else c :: cs
  | [] => []

def name? (input : List Char) : Option (String × List Char) :=
  let taken := input.takeWhile isNameRest
  if taken.isEmpty || !isNameStart taken.head! then none
  else some (String.ofList taken, input.drop taken.length)

inductive TagEnd where
  | open
  | selfClosing

def attributes? : Nat → List Char →
    Option (List (String × String) × TagEnd × List Char)
  | 0, _ => none
  | fuel + 1, input =>
      match skipSpace input with
      | '>' :: rest => some ([], .open, rest)
      | '/' :: '>' :: rest => some ([], .selfClosing, rest)
      | input => do
          let (key, afterKey) ← name? input
          let afterEquals := skipSpace afterKey
          let quote ← match afterEquals with
            | '=' :: q :: rest => if q == '"' || q == '\'' then some (q, rest) else none
            | _ => none
          let (quote, valueInput) := quote
          let value := valueInput.takeWhile (· != quote)
          let afterValue := valueInput.drop value.length
          match afterValue with
          | _ :: rest =>
              if value.length < valueInput.length then
                let (tail, ending, rest) ← attributes? fuel rest
                some ((key, String.ofList value) :: tail, ending, rest)
              else none
          | [] => none

def closing? (expected : String) (input : List Char) : Option (List Char) :=
  match input with
  | '<' :: '/' :: rest => do
      let (actual, rest) ← name? rest
      if actual != expected then none
      else match skipSpace rest with
        | '>' :: tail => some tail
        | _ => none
  | _ => none

mutual
  def node? : Nat → List Char → Option (Node × List Char)
    | 0, _ => none
    | fuel + 1, input =>
        match input with
        | '<' :: rest => do
            let (name, afterName) ← name? rest
            let (attributes, ending, afterTag) ← attributes? fuel afterName
            match ending with
            | .selfClosing => some (.element name attributes [], afterTag)
            | .open =>
                let (children, afterChildren) ← children? fuel afterTag
                let afterClose ← closing? name afterChildren
                some (.element name attributes children, afterClose)
        | _ =>
            let value := input.takeWhile (· != '<')
            if value.isEmpty then none
            else some (.text (String.ofList value), input.drop value.length)

  def children? : Nat → List Char → Option (List Node × List Char)
    | 0, _ => none
    | fuel + 1, input =>
        match input with
        | '<' :: '/' :: _ => some ([], input)
        | [] => none
        | _ => do
            let (head, rest) ← node? fuel input
            let (tail, rest) ← children? fuel rest
            some (head :: tail, rest)
end

def document? (input : List Char) : Option Document :=
  let fuel := input.length + 1
  let rec loop : Nat → List Char → Option (List Node)
    | 0, _ => none
    | _fuel + 1, [] => some []
    | fuel + 1, input => do
        let (head, rest) ← node? fuel input
        let tail ← loop fuel rest
        some (head :: tail)
  Document.mk <$> loop fuel input

end Internal

/-- Parse a complete UTF-8 byte string in the supported HTML fragment grammar. -/
def parser : Silmaril.Parse.ByteParse.Parser Document := fun input stop pos =>
  let window := input.extract pos stop
  match String.fromUTF8? window with
  | none => .err ⟨pos, .utf8⟩
  | some text =>
      match Internal.document? text.toList with
      | none => .err ⟨pos, .other "HTML fragment"⟩
      | some document => .ok document stop

/-- Parse a complete UTF-8 byte string in the supported HTML fragment grammar. -/
def parse? (bytes : Bytes) : Option Document :=
  match Silmaril.Parse.ByteParse.runAll parser bytes.toByteArray with
  | .ok document => some document
  | .error _ => none

end Silmaril.Parse.Html
