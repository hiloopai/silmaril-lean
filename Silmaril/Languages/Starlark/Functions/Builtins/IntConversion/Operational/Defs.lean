module

public import Silmaril.Languages.Starlark.Functions.Builtins.IntConversion.Defs
public import Silmaril.Languages.Starlark.IntegerText.Operational.Defs
public import Silmaril.Languages.Starlark.Binary64.Truncation.Operational.Defs

public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists

abbrev FitsBaseWord (n : Int) : Prop := -2147483648 ≤ n ∧ n ≤ 2147483647
abbrev LegalIntBase (n : Int) : Prop := n = 0 ∨ (2 ≤ n ∧ n ≤ 36)

inductive ChecksIntBase : Option Lists.Value → Except Error Nat → Prop where
  | defaultBase : ChecksIntBase none (.ok 10)
  | wordOverflow {n : Int} : ¬FitsBaseWord n →
      ChecksIntBase (some (.scalar (.int n))) (.error (.intBaseType (.scalar (.int n))))
  | rangeFault {n : Int} : FitsBaseWord n → ¬LegalIntBase n →
      ChecksIntBase (some (.scalar (.int n))) (.error (.intBaseRange n))
  | valid {n : Int} : FitsBaseWord n → LegalIntBase n → ChecksIntBase (some (.scalar (.int n))) (.ok n.toNat)
  | typeFault {value : Lists.Value} : (∀ n, value ≠ .scalar (.int n)) →
      ChecksIntBase (some value) (.error (.intBaseType value))

inductive ReadsIntText (text : Lists.Value) (bytes : Array UInt8) (base : Nat) : Except Error Int → Prop where
  | cutoff : intTextLimit < bytes.size → ReadsIntText text bytes base (.error (.intTextLimit bytes.size))
  | numeral {n : Int} : bytes.size ≤ intTextLimit → IntegerText.ReadsInteger base (bytes.toList.map Char.ofUInt8) n →
      ReadsIntText text bytes base (.ok n)
  | invalid : bytes.size ≤ intTextLimit → (∀ n, ¬IntegerText.ReadsInteger base (bytes.toList.map Char.ofUInt8) n) →
      ReadsIntText text bytes base (.error (.intLiteral base text))

inductive IntNumbers : IntNumber → Except Error Int → Prop where
  | trueValue : IntNumbers (.boolean true) (.ok 1)
  | falseValue : IntNumbers (.boolean false) (.ok 0)
  | integer (n : Int) : IntNumbers (.integer n) (.ok n)
  | float {bits : UInt64} {n : Int} : Binary64.TruncatesInt bits (.ok n) → IntNumbers (.binary64 bits) (.ok n)
  | infinity {bits : UInt64} : Binary64.TruncatesInt bits (.error .infinity) →
      IntNumbers (.binary64 bits) (.error .intInfinity)
  | nan {bits : UInt64} : Binary64.TruncatesInt bits (.error .nan) → IntNumbers (.binary64 bits) (.error .intNaN)
  | typeFault (value : Lists.Value) : IntNumbers (.other value) (.error (.builtinType .intConvert value))

inductive ConvertsInt (value : Lists.Value) (base : Option Lists.Value) : Except Error Int → Prop where
  | explicitBase {parameter : Lists.Value} : value.stringBytes? = none → base = some parameter →
      ConvertsInt value base (.error .intExplicitBase)
  | numeric {out : Except Error Int} : value.stringBytes? = none → base = none →
      IntNumbers (IntNumber.ofValue value) out → ConvertsInt value base out
  | badBase {bytes : Array UInt8} {error : Error} : value.stringBytes? = some bytes →
      ChecksIntBase base (.error error) → ConvertsInt value base (.error error)
  | text {bytes : Array UInt8} {radix : Nat} {out : Except Error Int} : value.stringBytes? = some bytes →
      ChecksIntBase base (.ok radix) → ReadsIntText value bytes radix out → ConvertsInt value base out

inductive IntCalls (actual : Actual) (state : State) : Outcome Lists.Value → Prop where
  | bindFault {error : Error} : unpackInt actual = .error error → IntCalls actual state (.error error state)
  | convertFault {value : Lists.Value} {base : Option Lists.Value} {error : Error} :
      unpackInt actual = .ok (value, base) → ConvertsInt value base (.error error) → IntCalls actual state (.error error state)
  | success {value : Lists.Value} {base : Option Lists.Value} {n : Int} :
      unpackInt actual = .ok (value, base) → ConvertsInt value base (.ok n) → IntCalls actual state (.ok (.scalar (.int n)) state)

end Silmaril.Languages.Starlark.Functions.Builtins
