module

public import Silmaril.Languages.Starlark.Functions.Arguments.Defs
public import Silmaril.Languages.Starlark.FloatText.Defs
import Silmaril.Languages.Starlark.Binary64.Arithmetic.Defs
import Silmaril.Numeric.Ieee754.SignedRationalRounding

public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists
open Numeric.Ieee754.Binary64Signs (withSign)
open Numeric.Ieee754.RationalRounding (roundPositive roundSigned overflowThreshold)

/-- Cap recognition independently of the exact scale used for rounding. -/
def floatTextLimit : Nat := 768

def floatExponentLimit : Nat := 4096

def floatMagnitude (token : FloatText.Finite) : Rat :=
  (token.coefficient : Rat) * (token.radix.powerBase : Rat) ^ token.exponent

/-- Boundary and signed encoding of the certified exact binary64 converter. -/
def floatOverflows (magnitude : Rat) : Prop := overflowThreshold ≤ magnitude

def floatRounded (negative : Bool) (magnitude : Rat) : UInt64 := roundSigned negative magnitude

def floatInfinity (negative : Bool) : UInt64 := withSign negative 0x7ff0000000000000

def floatNaN : UInt64 := 0x7ff8000000000001

def floatBool (flag : Bool) : UInt64 := if flag then 0x3ff0000000000000 else 0

/-- Text recognizes special values explicitly. For a finite spelling, a
rounded infinity is a range fault, not a successful special value. -/
def floatToken : FloatText.Token → Except Error UInt64
  | .infinity negative => .ok (floatInfinity negative)
  | .nan => .ok floatNaN
  | .finite token =>
    if token.coefficient = 0 then .ok (roundSigned token.negative 0)
    else if token.exponent.natAbs > floatExponentLimit then .error (.floatExponentLimit token.exponent)
    else
      let magnitude := roundPositive (floatMagnitude token)
      if magnitude = 0x7ff0000000000000 then .error .floatTextRange
      else .ok (withSign token.negative magnitude)

def floatText (value : Lists.Value) (bytes : Array UInt8) : Except Error UInt64 :=
  if bytes.isEmpty then .error .floatEmptyText
  else if bytes.size > floatTextLimit then .error (.floatTextLimit bytes.size)
  else match FloatText.parse (bytes.toList.map Char.ofUInt8) with
    | none => .error (.floatLiteral value)
    | some token => floatToken token

inductive FloatCarrier where
  | boolean (flag : Bool)
  | integer (value : Int)
  | binary64 (bits : UInt64)
  | text (value : Lists.Value) (bytes : Array UInt8)
  | other (value : Lists.Value)

def FloatCarrier.ofValue : Lists.Value → FloatCarrier
  | .scalar (.bool flag) => .boolean flag
  | .scalar (.int value) => .integer value
  | .scalar (.float bits) => .binary64 bits
  | value => match value.stringBytes? with
    | some bytes => .text value bytes
    | none => .other value

def convertFloat : FloatCarrier → Except Error UInt64
  | .boolean flag => .ok (floatBool flag)
  | .integer value => match Binary64.intToFinite? value with
    | some bits => .ok bits
    | none => .error .floatIntegerRange
  | .binary64 bits => .ok bits
  | .text value bytes => floatText value bytes
  | .other value => .error (.builtinType .floatConvert value)

@[expose] def floatCallResult (actual : Actual) : Except Error Lists.Value := do
  if !actual.keywords.isEmpty then throw .floatKeyword
  match actual.positional with
  | [] => return .scalar (.float 0)
  | [value] => return .scalar (.float (← convertFloat (FloatCarrier.ofValue value)))
  | values => throw (.builtinArity .floatConvert 0 1 values.length)

@[expose] def floatCall (actual : Actual) : Meaning Lists.Value := fromExcept (floatCallResult actual)

end Silmaril.Languages.Starlark.Functions.Builtins
