module

public import Silmaril.Languages.Starlark.Functions.Arguments.Defs
public import Silmaril.Languages.Starlark.IntegerText.Defs
public import Silmaril.Languages.Starlark.Binary64.Truncation.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists

/-- Unpack untyped slots first. In particular, no conversion can mask a
later keyword error or missing `x`. Presence of `base` is not its value. -/
def unpackInt (actual : Actual) : Except Error (Lists.Value × Option Lists.Value) := do
  if actual.positional.length > 2 then throw (.builtinArity .intConvert 1 2 actual.positional.length)
  let valueSlot : Binding := ⟨.local, "x"⟩
  let baseSlot : Binding := ⟨.local, "base"⟩
  let signature : Signature := { positional := [⟨valueSlot, none⟩, ⟨baseSlot, none⟩] }
  let (named, _) ← actual.keywords.foldlM (bindKeyword signature)
    ([valueSlot, baseSlot].zip actual.positional, [])
  let some value := named.lookup valueSlot | throw (.missingArguments ["x"])
  return (value, named.lookup baseSlot)

/-- The pin uses signed 32-bit conversion, then restricts the range.
An integer outside the signed 32-bit range has the same error as a bad type. -/
def checkedIntBase : Option Lists.Value → Except Error Nat
  | none => .ok 10
  | some (.scalar (.int base)) =>
    if base < -2147483648 ∨ 2147483647 < base then .error (.intBaseType (.scalar (.int base)))
    else if base = 0 ∨ (2 ≤ base ∧ base ≤ 36) then .ok base.toNat
    else .error (.intBaseRange base)
  | some other => .error (.intBaseType other)

/-- A source-level bound on work, not on numeric result magnitude. -/
def intTextLimit : Nat := 4096

def intText (value : Lists.Value) (bytes : Array UInt8) (base : Nat) : Except Error Int :=
  if bytes.size > intTextLimit then .error (.intTextLimit bytes.size)
  else
    match IntegerText.parse base (bytes.toList.map Char.ofUInt8) with
    | none => .error (.intLiteral base value)
    | some integer => .ok integer

def intTruncationError : Binary64.TruncationError → Error
  | .infinity => .intInfinity
  | .nan => .intNaN

inductive IntNumber where
  | boolean (flag : Bool)
  | integer (value : Int)
  | binary64 (bits : UInt64)
  | other (value : Lists.Value)

def IntNumber.ofValue : Lists.Value → IntNumber
  | .scalar (.bool flag) => .boolean flag
  | .scalar (.int value) => .integer value
  | .scalar (.float bits) => .binary64 bits
  | unsupported => .other unsupported

def intNumber : IntNumber → Except Error Int
  | .boolean flag => .ok (if flag then 1 else 0)
  | .integer i => .ok i
  | .binary64 bits => (Binary64.truncateInt bits).mapError intTruncationError
  | .other value => .error (.builtinType .intConvert value)

def intNonText (value : Lists.Value) : Option Lists.Value → Except Error Int
  | some _ => .error .intExplicitBase
  | none => intNumber (IntNumber.ofValue value)

def convertInt (value : Lists.Value) (base : Option Lists.Value) : Except Error Int :=
  match value.stringBytes? with
  | none => intNonText value base
  | some bytes => do
    let radix ← checkedIntBase base
    intText value bytes radix

def intCallResult (actual : Actual) : Except Error Lists.Value := do
  let (value, base) ← unpackInt actual
  let integer ← convertInt value base
  return .scalar (.int integer)

def intCall (actual : Actual) : Meaning Lists.Value := fromExcept (intCallResult actual)

end Silmaril.Languages.Starlark.Functions.Builtins
