module

public import Silmaril.Languages.Starlark.Functions.Arguments.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.StringRender.Fragments.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists

/-- Named fields leave positional numbering alone. -/
inductive FormatNumbering where
  | unused
  | manual
  | automatic (next : Nat)

inductive FormatMode where
  | literal
  | openBrace
  | closeBrace
  | field (reversed : List UInt8)

/-- Split at the first delimiter, discarding it when present. -/
def cutFormat (delimiter : UInt8) (input : List UInt8) : List UInt8 × Option (List UInt8) :=
  let (before, suffix) := input.span (· != delimiter)
  (before, match suffix with | [] => none | _ :: tail => some tail)

structure FormatField where
  name : List UInt8
  conversion : List UInt8
  specification : List UInt8

/-- Pinned Go separates the first bang before it considers a colon. -/
def parseFormatField (body : List UInt8) : FormatField :=
  match cutFormat 33 body with
  | (name, some rest) =>
    let (conversion, specification) := cutFormat 58 rest
    ⟨name, conversion, specification.getD []⟩
  | (_, none) =>
    let (name, specification) := cutFormat 58 body
    ⟨name, [115], specification.getD []⟩

/-- Pinned amd64 Go uses signed 64-bit arithmetic and abandons numeric
classification as soon as a step is negative or reaches a nondigit. -/
def formatDecimal : List UInt8 → Int64 → Option Nat
  | [], accumulator => some accumulator.toInt.toNat
  | byte :: rest, accumulator =>
    if byte < 48 || byte > 57 then none
    else
      let next := accumulator * 10 + Int64.ofNat (byte.toNat - 48)
      if next < 0 then none else formatDecimal rest next

def formatNamed (args : Actual) (name : List UInt8) : Except Error Lists.Value :=
  match args.keywords.find? (fun entry => entry.1.toUTF8.data.toList == name) with
  | some (_, value) => .ok value
  | none =>
    if name.contains 46 then .error (.formatAttribute name)
    else if name.contains 91 then .error (.formatElement name)
    else if name.contains 123 then .error .formatNested
    else .error (.formatMissingKeyword name)

def formatPositional (args : Actual) (index : Nat) (next : FormatNumbering) :
    Except Error (FormatNumbering × Lists.Value) :=
  match args.positional[index]? with
  | some value => .ok (next, value)
  | none => .error (.formatIndex index)

/-- A numbering conflict precedes positional lookup. Named lookups use the
first matching entry of the reached expanded keyword list. -/
def selectFormat (args : Actual) (numbering : FormatNumbering) (name : List UInt8) :
    Except Error (FormatNumbering × Lists.Value) :=
  match name with
  | [] =>
    match numbering with
    | .manual => .error .formatAutomaticAfterManual
    | .unused => formatPositional args 0 (.automatic 1)
    | .automatic index => formatPositional args index (.automatic (index + 1))
  | _ :: _ =>
    match formatDecimal name 0 with
    | none => (numbering, ·) <$> formatNamed args name
    | some index =>
      match numbering with
      | .automatic _ => .error .formatManualAfterAutomatic
      | .unused | .manual => formatPositional args index .manual

/-- Field lookup precedes specification and conversion validation. -/
def formatField (heap : Heap) (args : Actual) (numbering : FormatNumbering) (body : List UInt8) :
    Except Error (FormatNumbering × FormatFragment) := do
  let field := parseFormatField body
  let (next, value) ← selectFormat args numbering field.name
  if !field.specification.isEmpty then .error (.formatSpec field.specification)
  else
    let quoted ←
      if field.conversion == [115] then .ok false
      else if field.conversion == [114] then .ok true
      else .error (.formatConversion field.conversion)
    (next, ·) <$> renderFragment heap quoted value

abbrev FormatTransition := FormatNumbering × FormatMode × Option FormatFragment

def advanceFormatField (heap : Heap) (args : Actual) (numbering : FormatNumbering)
    (reversed : List UInt8) (byte : UInt8) : Except Error FormatTransition :=
  if byte == 125 then
    (fun (next, piece) => (next, .literal, some piece)) <$> formatField heap args numbering reversed.reverse
  else .ok (numbering, .field (byte :: reversed), none)

/-- A pending brace needs at most one byte of lookahead. Only a reached
field is parsed and rendered. -/
def advanceFormat (heap : Heap) (args : Actual) (numbering : FormatNumbering) (mode : FormatMode)
    (byte : UInt8) : Except Error FormatTransition :=
  match mode with
  | .literal =>
    if byte == 123 then .ok (numbering, .openBrace, none)
    else if byte == 125 then .ok (numbering, .closeBrace, none)
    else .ok (numbering, .literal, some (.piece (.byte byte)))
  | .openBrace =>
    if byte == 123 then .ok (numbering, .literal, some (.piece (.byte byte)))
    else advanceFormatField heap args numbering [] byte
  | .closeBrace =>
    if byte == 125 then .ok (numbering, .literal, some (.piece (.byte byte)))
    else .error .formatSingleClose
  | .field reversed => advanceFormatField heap args numbering reversed byte

def finishFormat : FormatMode → Except Error Unit
  | .literal => .ok ()
  | .closeBrace => .error .formatSingleClose
  | .openBrace | .field _ => .error .formatUnmatchedOpen

def scanFormat (heap : Heap) (args : Actual) : List UInt8 → FormatNumbering → FormatMode →
    List FormatFragment → Except Error (List FormatFragment)
  | [], _, mode, reversed => (fun () => reversed.reverse) <$> finishFormat mode
  | byte :: rest, numbering, mode, reversed => do
    let (next, mode, piece) ← advanceFormat heap args numbering mode byte
    scanFormat heap args rest next mode (match piece with | none => reversed | some part => part :: reversed)

def formatQuery (heap : Heap) (template : Array UInt8) (args : Actual) : Except Error Lists.Value := do
  let pieces ← scanFormat heap args template.toList .unused .literal []
  packFragments pieces

def formatAt (template : Array UInt8) (args : Actual) : Meaning Lists.Value := fun state =>
  fromExcept (formatQuery state.heap template args) state

end Silmaril.Languages.Starlark.Functions.Builtins
