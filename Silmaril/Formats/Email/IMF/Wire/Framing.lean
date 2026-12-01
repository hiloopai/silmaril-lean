module

public import Silmaril.Formats.Email.IMF.Wire.Octets

/-! # Deterministic physical lines, header section and body -/

@[expose] public section

namespace Silmaril.Formats.Email.IMF.Wire

open FieldValues Message

structure Lines where
  complete : List Octets
  finalLine : Octets
  deriving DecidableEq, Repr

def Lines.wire (ls : Lines) : Octets :=
  ls.complete.flatMap (· ++ [13, 10]) ++ ls.finalLine

/-- Only CR followed immediately by LF ends a physical line. Leave bare CR
and LF available to the §4 productions. -/
def splitAux (currentRev : Octets) : Octets → Lines
  | [] => ⟨[], currentRev.reverse⟩
  | 13 :: 10 :: rest =>
    let ls := splitAux [] rest
    ⟨currentRev.reverse :: ls.complete, ls.finalLine⟩
  | b :: rest => splitAux (b :: currentRev) rest

def splitLines := splitAux []

/-- Split at the first colon, keeping the original spelling and pre-colon WSP. -/
def firstField? (line : Octets) : Option RawField := do
  let left := line.takeWhile (· != 58)
  let 58 :: body := line.dropWhile (· != 58) | none
  let name := left.takeWhile (!wsp ·)
  let pad := left.dropWhile (!wsp ·)
  let f : RawField := ⟨name, pad, body⟩
  guard (f.validName && pad.all wsp)
  return f

def pushLine? (line : Octets) (fieldsRev : List RawField) : Option (List RawField) :=
  if line.head?.any wsp then do
    let f :: fs := fieldsRev | none
    return { f with body := f.body ++ [13, 10] ++ line } :: fs
  else return (← firstField? line) :: fieldsRev

/-- Consume terminated lines until the first empty one. Once encountered,
the entire suffix, including all later empty lines, belongs to the body. -/
def readSection (finalLine : Octets) (fieldsRev : List RawField) :
    List Octets → Option Frame
  | [] => if finalLine.isEmpty then some ⟨fieldsRev.reverse, none⟩ else none
  | line :: rest =>
    if line.isEmpty then some ⟨fieldsRev.reverse, some (Lines.mk rest finalLine).wire⟩
    else do readSection finalLine (← pushLine? line fieldsRev) rest

def scan (src : Octets) : Option Frame :=
  let ls := splitLines src
  readSection ls.finalLine [] ls.complete

def encoded (e : Encoding) (line : Octets) : Bool :=
  match e with
  | .ascii => line.all (· ≤ 127)
  | .utf8 => (String.fromUTF8? line.toByteArray).isSome

def lineOK (e : Encoding) (line : Octets) : Bool := line.length ≤ 998 && encoded e line

/-- Section 2.2 envelope of a modern physical header line. Multibyte
characters are validated by the independent encoding check. -/
def headerChar (b : UInt8) : Bool := wsp b || vchar b || 128 ≤ b

def Lines.all (ls : Lines) (test : Octets → Bool) : Bool :=
  ls.complete.all test && test ls.finalLine

def fieldLines (f : RawField) := splitLines (f.name ++ f.beforeColon ++ [58] ++ f.body)

def sectionOK (e : Encoding) (f : Frame) : Bool :=
  f.fields.all (fun h => (fieldLines h).all (lineOK e)) &&
    f.body.all (fun body => (splitLines body).all (lineOK e))

/-- The first line of a field-body slice has a name and colon before it.
Every later physical line belongs wholly to that slice. -/
def modernHeaderLines (ls : Lines) : Bool :=
  ls.all (List.all · headerChar) &&
    (ls.complete ++ [ls.finalLine]).tail.all fun line => !line.all wsp

def modernField (f : RawField) : Bool :=
  f.beforeColon.isEmpty && modernHeaderLines (fieldLines f)

def modernSection (f : Frame) : Bool :=
  f.fields.all modernField && f.body.all fun body =>
    (splitLines body).all fun line => line.all fun b => b != 0 && b != 13 && b != 10

/-- Structural correspondence, the physical octet limit and encoding hold
on receipt too. The §4 body permits each ASCII byte individually, including
NUL, bare LF and bare CR. -/
def framed (e : Encoding) (p : Profile) (f : Frame) : Prop :=
  scan f.wire = some f ∧ sectionOK e f ∧ (p = .receive ∨ modernSection f)

instance (e p f) : Decidable (framed e p f) := by unfold framed; infer_instance

def frame? (e : Encoding) (p : Profile) (src : Octets) : Option Frame := do
  let f ← scan src
  guard (sectionOK e f && (p == .receive || modernSection f))
  return f

end Silmaril.Formats.Email.IMF.Wire
