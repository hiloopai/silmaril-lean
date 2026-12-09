module

public import Silmaril.Languages.Starlark.Functions.Builtins.FloatConversion.Defs
public import Silmaril.Languages.Starlark.FloatText.Operational.Defs

public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists

inductive RoundsFloat : FloatText.Token → Except Error UInt64 → Prop where
  | nan : RoundsFloat .nan (.ok floatNaN)
  | infinity (negative) : RoundsFloat (.infinity negative) (.ok (floatInfinity negative))
  | zero {n : FloatText.Finite} : n.coefficient = 0 →
      RoundsFloat (.finite n) (.ok (floatRounded n.negative 0))
  | cutoff {n : FloatText.Finite} : n.coefficient ≠ 0 → floatExponentLimit < n.exponent.natAbs →
      RoundsFloat (.finite n) (.error (.floatExponentLimit n.exponent))
  | range {n : FloatText.Finite} : n.coefficient ≠ 0 → n.exponent.natAbs ≤ floatExponentLimit →
      floatOverflows (floatMagnitude n) → RoundsFloat (.finite n) (.error .floatTextRange)
  | finite {n : FloatText.Finite} : n.coefficient ≠ 0 → n.exponent.natAbs ≤ floatExponentLimit →
      ¬ floatOverflows (floatMagnitude n) →
      RoundsFloat (.finite n) (.ok (floatRounded n.negative (floatMagnitude n)))

inductive ReadsFloatText (value : Lists.Value) (bytes : Array UInt8) : Except Error UInt64 → Prop where
  | empty : bytes.isEmpty = true → ReadsFloatText value bytes (.error .floatEmptyText)
  | cutoff : bytes.isEmpty = false → floatTextLimit < bytes.size →
      ReadsFloatText value bytes (.error (.floatTextLimit bytes.size))
  | invalid : bytes.isEmpty = false → bytes.size ≤ floatTextLimit →
      (∀ token, ¬FloatText.ReadsToken (bytes.toList.map Char.ofUInt8) token) →
      ReadsFloatText value bytes (.error (.floatLiteral value))
  | token {token out} : bytes.isEmpty = false → bytes.size ≤ floatTextLimit →
      FloatText.ReadsToken (bytes.toList.map Char.ofUInt8) token → RoundsFloat token out →
      ReadsFloatText value bytes out

inductive ConvertsFloat : FloatCarrier → Except Error UInt64 → Prop where
  | boolean (flag) : ConvertsFloat (.boolean flag) (.ok (floatBool flag))
  | integer {value : Int} : ¬ floatOverflows (value.natAbs : Rat) →
      ConvertsFloat (.integer value) (.ok (floatRounded (decide (value < 0)) (value.natAbs : Rat)))
  | integerRange {value : Int} : floatOverflows (value.natAbs : Rat) →
      ConvertsFloat (.integer value) (.error .floatIntegerRange)
  | binary64 (bits) : ConvertsFloat (.binary64 bits) (.ok bits)
  | text {value bytes out} : ReadsFloatText value bytes out → ConvertsFloat (.text value bytes) out
  | other (value) : ConvertsFloat (.other value) (.error (.builtinType .floatConvert value))

/-- Argument selection precedes conversion. Neither path changes any part
of the reached caller state, including the heap, stack and guard counts. -/
inductive FloatCalls (actual : Actual) (state : State) : Outcome Lists.Value → Prop where
  | keyword : actual.keywords ≠ [] → FloatCalls actual state (.error .floatKeyword state)
  | zero : actual.keywords = [] → actual.positional = [] →
      FloatCalls actual state (.ok (.scalar (.float 0)) state)
  | arity : actual.keywords = [] → 1 < actual.positional.length →
      FloatCalls actual state (.error (.builtinArity .floatConvert 0 1 actual.positional.length) state)
  | converts {value out} : actual.keywords = [] → actual.positional = [value] →
      ConvertsFloat (FloatCarrier.ofValue value) out →
      FloatCalls actual state (match out with
        | .ok bits => .ok (.scalar (.float bits)) state
        | .error err => .error err state)

end Silmaril.Languages.Starlark.Functions.Builtins
