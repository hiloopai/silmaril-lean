module

public import Silmaril.Languages.Starlark.Functions.Builtins.Fail.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.StringRender.Aggregate.Operational.Defs

public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists

inductive FailSeparates : Option (Array UInt8) → List (String × Lists.Value) → Except Error (Array UInt8) → Prop where
  | default : FailSeparates none [] (.ok #[32])
  | done (bytes) : FailSeparates (some bytes) [] (.ok bytes)
  | unknown {seen name value rest} : name ≠ "sep" →
      FailSeparates seen ((name, value) :: rest) (.error (.builtinKeyword .fail name))
  | repeated {bytes value rest} :
      FailSeparates (some bytes) (("sep", value) :: rest) (.error (.multipleArgumentValues "sep"))
  | wrongType {value rest} : value.stringBytes? = none →
      FailSeparates none (("sep", value) :: rest) (.error (.failSeparatorType value))
  | bound {bytes value rest out} : value.stringBytes? = some bytes → FailSeparates (some bytes) rest out →
      FailSeparates none (("sep", value) :: rest) out

inductive FailPieces (heap : Heap) (value : Lists.Value) : Except Error (Array UInt8) → Prop where
  | fault {error} : HeapStringRenders heap .str value (.error error) → FailPieces heap value (.error error)
  | bytes {rendered bytes} : HeapStringRenders heap .str value (.ok rendered) → rendered.stringBytes? = some bytes →
      FailPieces heap value (.ok bytes)
  | nontext {rendered} : HeapStringRenders heap .str value (.ok rendered) → rendered.stringBytes? = none →
      FailPieces heap value (.error (.builtinType .fail value))

/-- The first reached render failure or size cutoff suppresses every suffix
render. The separator is charged only between arguments. -/
inductive FailWrites (heap : Heap) (sep : Array UInt8) :
    Array UInt8 → Bool → List Lists.Value → Except Error (Array UInt8) → Prop where
  | done {written first} : FailWrites heap sep written first [] (.ok written)
  | fault {written first value rest error} : FailPieces heap value (.error error) →
      FailWrites heap sep written first (value :: rest) (.error error)
  | oversized {written first value rest piece} : FailPieces heap value (.ok piece) →
      sequenceSizeLimit < (written ++ ((if first then #[] else sep) ++ piece)).size →
      FailWrites heap sep written first (value :: rest)
        (.error (.sequenceSizeLimit (written ++ ((if first then #[] else sep) ++ piece)).size))
  | next {written first value rest piece out} : FailPieces heap value (.ok piece) →
      (written ++ ((if first then #[] else sep) ++ piece)).size ≤ sequenceSizeLimit →
      FailWrites heap sep (written ++ ((if first then #[] else sep) ++ piece)) false rest out →
      FailWrites heap sep written first (value :: rest) out

inductive FailCalls (actual : Actual) (state : State) : Outcome Lists.Value → Prop where
  | keyword {error} : FailSeparates none actual.keywords (.error error) → FailCalls actual state (.error error state)
  | render {sep error} : FailSeparates none actual.keywords (.ok sep) →
      FailWrites state.heap sep failPrefix true actual.positional (.error error) → FailCalls actual state (.error error state)
  | message {sep bytes} : FailSeparates none actual.keywords (.ok sep) →
      FailWrites state.heap sep failPrefix true actual.positional (.ok bytes) →
      FailCalls actual state (.error (.explicitFail bytes) state)

end Silmaril.Languages.Starlark.Functions.Builtins
