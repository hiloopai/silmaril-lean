module

public import Silmaril.Formats.Dasl.Json.Index.Defs
public import Silmaril.Prelude.Bytes.Defs

/-! Compositional source evidence for the DASL JSON profile. Offsets count UTF-8
bytes. Each constructor accounts for its interval, with children and layout
meeting at shared endpoints. A whole-document proof ties the endpoints to the
captured source's entire extent. -/

@[expose] public section

namespace Silmaril.Formats.Dasl.Json.Source

open Index

inductive Mode where
  | json | ndjson
  deriving DecidableEq, Repr

/-- Compare a complete token or layout fragment with the source's exact bytes. -/
def TextAt (source : KBytes) (start : Nat) (text : String) : Prop :=
  source.readLE start text.utf8ByteSize = some (KBytes.leVal text.toUTF8.data.toList)

inductive Layout where
  | trivia
  | punctuation (char : Char)
  | lineBreak
  | lineEnd
  deriving DecidableEq, Repr

/-- RFC 8259 permits four whitespace characters. Within NDJSON lines the
profile permits space and tab only. A record separator is LF or CRLF. -/
def horizontal (c : Char) : Bool := c == ' ' || c == '\t'

def whitespace (mode : Mode) (c : Char) : Bool :=
  horizontal c || (mode == .json && (c == '\r' || c == '\n'))

def dropLineBreak : List Char → Option (List Char)
  | '\n' :: rest | '\r' :: '\n' :: rest => some rest
  | _ => none

def Layout.accepts (mode : Mode) (layout : Layout) (text : String) : Bool :=
  let rest := text.toList.dropWhile (whitespace mode)
  match layout with
  | .trivia => rest.isEmpty
  | .punctuation wanted => match rest with
    | c :: rest => c == wanted && rest.all (whitespace mode)
    | [] => false
  | .lineBreak => (dropLineBreak rest).any (·.all horizontal)
  | .lineEnd => rest.isEmpty || dropLineBreak rest == some []

/-- A checked layout fragment, with a half-open source interval. -/
inductive AtLayout (source : KBytes) (mode : Mode) (layout : Layout) : Nat → Nat → Prop where
  | checked {start : Nat} (text : String) (bytes : TextAt source start text)
      (accepted : layout.accepts mode text = true) :
      AtLayout source mode layout start (start + text.utf8ByteSize)

/-- Source-independent checks for the width, packing, and grammar of a layout fragment. -/
structure AtLayout.TokenChecks (mode : Mode) (kind : Layout) (text : String)
    (width packed : Nat) : Prop where
  width_eq : text.utf8ByteSize = width
  packed_eq : KBytes.leVal text.toUTF8.data.toList = packed
  accepted : kind.accepts mode text = true

/- Explicit grammars for the semantic profile and its two container sequences.
Sequence joins combine adjacent ranges without flattening either operand. -/
mutual
  inductive Parsed (source : KBytes) (mode : Mode) : Nat → Nat → Value → Prop where
    | scalar {start : Nat} {value : Value} (text : String) (bytes : TextAt source start text)
        (accepted : scalarToken? text = some value) :
        Parsed source mode start (start + text.utf8ByteSize) value
    | array {a b c d n : Nat} {items : Sequence Value n}
        (openBracket : AtLayout source mode (.punctuation '[') a b)
        (elements : Elements source mode (.punctuation ',') b c items)
        (closeBracket : AtLayout source mode (.punctuation ']') c d) :
        Parsed source mode a d items.value
    | object {a b c d n : Nat} {members : Sequence (String × Value) n}
        (openBrace : AtLayout source mode (.punctuation '{') a b)
        (fields : Members source mode b c members)
        (closeBrace : AtLayout source mode (.punctuation '}') c d)
        (index : Object members) : Parsed source mode a d index.value

  inductive Elements (source : KBytes) (mode : Mode) :
      Layout → {n : Nat} → Nat → Nat → Sequence Value n → Prop where
    | empty (separator : Layout) (offset : Nat) : Elements source mode separator offset offset (Sequence.ofArray #[])
    | single {separator : Layout} {a b : Nat} {value : Value} (element : Parsed source mode a b value) :
        Elements source mode separator a b (Sequence.ofArray #[value])
    | append {separator : Layout} {a b c d n m : Nat} {left : Sequence Value n} {right : Sequence Value m}
        (leftNonempty : 0 < n) (rightNonempty : 0 < m)
        (first : Elements source mode separator a b left)
        (gap : AtLayout source mode separator b c) (second : Elements source mode separator c d right) :
        Elements source mode separator a d (left.append right)

  inductive Members (source : KBytes) (mode : Mode) :
      {n : Nat} → Nat → Nat → Sequence (String × Value) n → Prop where
    | empty (offset : Nat) : Members source mode offset offset (Sequence.ofArray #[])
    | single {start middle stop : Nat} {key : String} {value : Value} (text : String)
        (bytes : TextAt source start text) (accepted : keyToken? text = some key)
        (colon : AtLayout source mode (.punctuation ':') (start + text.utf8ByteSize) middle)
        (child : Parsed source mode middle stop value) :
        Members source mode start stop (Sequence.ofArray #[(key, value)])
    | append {a b c d n m : Nat} {left : Sequence (String × Value) n}
        {right : Sequence (String × Value) m} (leftNonempty : 0 < n) (rightNonempty : 0 < m)
        (first : Members source mode a b left)
        (gap : AtLayout source mode (.punctuation ',') b c) (second : Members source mode c d right) :
        Members source mode a d (left.append right)
end

/-- The exact captured source, including document margins and NDJSON framing. -/
inductive Document (source : KBytes) : Mode → Value → Prop where
  | json {start stop : Nat} {value : Value} (wellFormed : source.wf = true)
      (leading : AtLayout source .json .trivia 0 start)
      (root : Parsed source .json start stop value)
      (trailing : AtLayout source .json .trivia stop source.len) : Document source .json value
  | ndjsonEmpty (wellFormed : source.wf = true) (empty : source.len = 0) :
      Document source .ndjson (Sequence.ofArray #[]).value
  | ndjson {start stop n : Nat} {rows : Sequence Value n} (wellFormed : source.wf = true)
      (leading : AtLayout source .ndjson .trivia 0 start)
      (nonempty : 0 < n) (values : Elements source .ndjson .lineBreak start stop rows)
      (trailing : AtLayout source .ndjson .lineEnd stop source.len) : Document source .ndjson rows.value

end Silmaril.Formats.Dasl.Json.Source
