module

public import Silmaril.Languages.Starlark.Functions.Builtins.StringQuote.Defs
public import Silmaril.Languages.Starlark.Binary64.GeneralFormat.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists

/-- The scalar spellings shared by stock conversion and format fields. -/
def scalarRenderText : Lists.Value → Option String
  | .scalar .none => some "None"
  | .scalar (.bool flag) => some (if flag then "True" else "False")
  | .scalar (.int number) => some (toString number)
  | .scalar (.float bits) => some (Binary64.generalFloatText false bits)
  | _ => none

/-- A fragment of the checked rendering plan. A quoted piece retains
the input bytes until the complete output size has been checked. -/
inductive FormatPiece where
  | byte (value : UInt8)
  | bytes (value : Array UInt8)
  | quoted (value : Array UInt8)

def FormatPiece.contents : FormatPiece → List UInt8
  | .byte value => [value]
  | .bytes value => value.toList
  | .quoted value => quoteStringBytes ⟨value⟩

def FormatPiece.size : FormatPiece → Nat
  | .byte _ => 1
  | .bytes value => value.size
  | .quoted value => quoteStringSize ⟨value⟩

/-- The admitted scalar renderings match Go for both conversions. The quote
plan retains the original bytes of text and raw strings. -/
def renderFormat (quoted : Bool) (value : Lists.Value) : Except Error FormatPiece :=
  match scalarRenderText value with
  | some text => .ok (.bytes text.toUTF8.data)
  | none =>
    match value.stringBytes? with
    | some bytes => .ok (if quoted then .quoted bytes else .bytes bytes)
    | none => .error (.formatValue value quoted)

/-- Quoting produces bounded output. Plain conversion returns a string
operand as-is, including raw-byte Starlark strings. -/
def stringRenderQuery (kind : StringRender) (value : Lists.Value) : Except Error Lists.Value :=
  match value.stringBytes? with
  | some bytes =>
    match kind with
    | .repr => (quoteString ⟨bytes⟩).map Lists.Value.ofStringBytes
    | .str => .ok value
  | none =>
    match scalarRenderText value with
    | some text => do
      checkSequenceSize text.utf8ByteSize
      return .string text
    | none => .error (.builtinType (.stringRender kind) value)

def stringRenderAt (kind : StringRender) (value : Lists.Value) : Meaning Lists.Value :=
  fromExcept (stringRenderQuery kind value)

end Silmaril.Languages.Starlark.Functions.Builtins
