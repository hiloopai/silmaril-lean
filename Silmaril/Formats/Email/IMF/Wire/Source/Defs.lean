module

public import Silmaril.Formats.Email.IMF.Wire.Defs
public import Silmaril.Prelude.Span.Defs

/-! Original-file coordinates for the IMF wire grammar. All offsets count octets. -/

@[expose] public section

namespace Silmaril.Formats.Email.IMF.Wire.Source

open FieldValues Message

/-- Frame the complete input with the existing physical-line and body rules. -/
def frame? (enc : Encoding) (p : Profile) (src : ByteArray) : Option Frame :=
  Wire.frame? enc p src.data.toList

/-- Checked extraction. A truncated window fails even if its available prefix parses. -/
def slice? (src : ByteArray) (span : Span.Absolute) : Option ByteArray :=
  if span.Fits src.size then some (src.extract span.start span.stop) else none

/-- The header section includes each field's terminating CRLF. -/
def headerSpan (f : Frame) : Span.Absolute := ⟨0, (f.fields.flatMap RawField.wire).length⟩

/-- A present body starts after the separator CRLF, even at EOF. -/
def bodySpan? (f : Frame) : Option Span.Absolute :=
  f.body.map fun body => ⟨(headerSpan f).stop + 2, body.length⟩

/-- Zero-based occurrence in wire order, including repeats. Folds and whitespace
after the colon belong to the field body. Its terminating CRLF lies outside. -/
def fieldBodySpan? (f : Frame) (i : Nat) : Option Span.Absolute :=
  f.fields[i]?.map fun field => ⟨field.bodyStart (f.fields.take i), field.body.length⟩

/-- Lift any whole-octet grammar to an exact, bounded interval of a file. -/
def ReadsAt {α : Type} (reads : Octets → α → Prop) (src : ByteArray)
    (span : Span.Absolute) (value : α) : Prop :=
  ∃ bytes, slice? src span = some bytes ∧ reads bytes.data.toList value

/-- The simple ASCII dot-atom recognizer consumes the complete selected span. -/
def readSimpleAt? (src : ByteArray) (span : Span.Absolute) : Option SimpleAddress := do
  let bytes ← slice? src span
  readSimpleAddress? bytes.data.toList

end Silmaril.Formats.Email.IMF.Wire.Source
