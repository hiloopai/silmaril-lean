module

public import Silmaril.Languages.Starlark.Binary64.DecimalFormat.Operational.Defs
public import Silmaril.Languages.Starlark.Binary64.GeneralFormat.Operational.Defs
public import Silmaril.Languages.Starlark.Lists.PercentFormat.Defs
public import Silmaril.Languages.Starlark.Binary64.Truncation.Operational.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.StringRender.Fragments.Operational.Defs

public section

namespace Silmaril.Languages.Starlark.Lists

open Silmaril.Languages.Starlark.Binary64
open Functions.Builtins (FormatPiece FormatFragment RendersFragment PacksFragments)

inductive PercentIntegerOperands (conversion : UInt8) : Value → Except Error Int → Prop where
  | integer (number : Int) : PercentIntegerOperands conversion (.scalar (.int number)) (.ok number)
  | float {bits : UInt64} {out : Except Binary64.TruncationError Int} :
      Binary64.TruncatesInt bits out →
      PercentIntegerOperands conversion (.scalar (.float bits)) (out.mapError (percentTruncationError conversion))
  | invalid {value : Value} :
      (∀ number, value ≠ .scalar (.int number)) → (∀ bits, value ≠ .scalar (.float bits)) →
      PercentIntegerOperands conversion value (.error (.percentIntegerType conversion value))

inductive PercentFloatOperands (conversion : UInt8) : Value → Except Error UInt64 → Prop where
  | float (bits : UInt64) : PercentFloatOperands conversion (.scalar (.float bits)) (.ok bits)
  | integer {number : Int} {bits : UInt64} :
      intToFinite? number = some bits → PercentFloatOperands conversion (.scalar (.int number)) (.ok bits)
  | overflow {number : Int} :
      intToFinite? number = none →
      PercentFloatOperands conversion (.scalar (.int number)) (.ok (percentFloatOverflowBits number))
  | invalid {value : Value} :
      (∀ bits, value ≠ .scalar (.float bits)) → (∀ number, value ≠ .scalar (.int number)) →
      PercentFloatOperands conversion value (.error (.percentFloatType conversion value))

inductive DecimalPercents (conversion : UInt8) (upper : Bool) (value : Value) :
    Except Error FormatPiece → Prop where
  | rendered {bits : UInt64} {text : String} :
      PercentFloatOperands conversion value (.ok bits) → DecimalFloatText bits upper text →
      DecimalPercents conversion upper value (.ok (.bytes text.toUTF8.data))
  | fault {error : Error} :
      PercentFloatOperands conversion value (.error error) → DecimalPercents conversion upper value (.error error)

inductive ScientificPercents (conversion : UInt8) (upper : Bool) (value : Value) :
    Except Error FormatPiece → Prop where
  | rendered {bits : UInt64} {text : String} :
      PercentFloatOperands conversion value (.ok bits) → ScientificFloatText bits upper text →
      ScientificPercents conversion upper value (.ok (.bytes text.toUTF8.data))
  | fault {error : Error} :
      PercentFloatOperands conversion value (.error error) → ScientificPercents conversion upper value (.error error)

inductive GeneralPercents (conversion : UInt8) (upper : Bool) (value : Value) :
    Except Error FormatPiece → Prop where
  | rendered {bits : UInt64} {text : String} :
      PercentFloatOperands conversion value (.ok bits) → GeneralFloatText bits upper text →
      GeneralPercents conversion upper value (.ok (.bytes text.toUTF8.data))
  | fault {error : Error} :
      PercentFloatOperands conversion value (.error error) → GeneralPercents conversion upper value (.error error)

inductive NumericPercents (conversion : UInt8) (value : Value) : Except Error FormatPiece → Prop where
  | converted {base : Nat} {upper : Bool} {out : Except Error Int} :
      percentIntegerStyle conversion = some (base, upper) → PercentIntegerOperands conversion value out →
      NumericPercents conversion value (out.map fun number => .bytes (percentIntegerText base upper number).toUTF8.data)
  | unknown : percentIntegerStyle conversion = none →
      NumericPercents conversion value (.error (.percentUnknown conversion))

inductive PercentCharacterInts (number : Int) : Except Error FormatPiece → Prop where
  | scalar : 0 ≤ number → number ≤ 0x10FFFF → (number < 0xD800 ∨ 0xDFFF < number) →
      PercentCharacterInts number (.ok (percentCharacterPiece (Char.ofNat number.toNat)))
  | surrogate : 0xD800 ≤ number → number ≤ 0xDFFF →
      PercentCharacterInts number (.ok (percentCharacterPiece '�'))
  | outOfRange : (number < 0 ∨ 0x10FFFF < number) →
      PercentCharacterInts number (.error (.percentCharacterCode number))

/-- A valid encoded scalar and a lone malformed byte are separate cases,
including when both yield the same bytes for U+FFFD. -/
inductive PercentCharacterStrings (bytes : ByteArray) : Except Error FormatPiece → Prop where
  | scalar {c : Char} {tail : ByteArray} :
      bytes = (String.utf8EncodeChar c).toByteArray ++ tail → tail.size = 0 →
      PercentCharacterStrings bytes (.ok (percentCharacterPiece c))
  | extra {c : Char} {tail : ByteArray} :
      bytes = (String.utf8EncodeChar c).toByteArray ++ tail → 0 < tail.size →
      PercentCharacterStrings bytes (.error .percentCharacterString)
  | malformed :
      (∀ c tail, bytes ≠ (String.utf8EncodeChar c).toByteArray ++ tail) → bytes.size = 1 →
      PercentCharacterStrings bytes (.ok (percentCharacterPiece '�'))
  | malformedWidth :
      (∀ c tail, bytes ≠ (String.utf8EncodeChar c).toByteArray ++ tail) → bytes.size ≠ 1 →
      PercentCharacterStrings bytes (.error .percentCharacterString)

inductive PercentCharacters : Value → Except Error FormatPiece → Prop where
  | integer {number : Int} {out : Except Error FormatPiece} :
      PercentCharacterInts number out → PercentCharacters (.scalar (.int number)) out
  | string {value : Value} {bytes : Array UInt8} {out : Except Error FormatPiece} :
      value.stringBytes? = some bytes → PercentCharacterStrings ⟨bytes⟩ out → PercentCharacters value out
  | type {value : Value} :
      value.stringBytes? = none → (∀ number, value ≠ .scalar (.int number)) →
      PercentCharacters value (.error (.percentCharacterType value))

inductive PercentConverts (heap : Heap) (value : Value) : UInt8 → Except Error FormatFragment → Prop where
  | plain {out} : RendersFragment heap false value out → PercentConverts heap value 115 out
  | quoted {out} : RendersFragment heap true value out → PercentConverts heap value 114 out
  | percent : PercentConverts heap value 37 (.ok (.piece (.byte 37)))
  | character {out} : PercentCharacters value out → PercentConverts heap value 99 (out.map FormatFragment.piece)
  | decimal {byte : UInt8} {upper : Bool} {out : Except Error FormatPiece} :
      byte ≠ 115 → byte ≠ 114 → byte ≠ 37 → byte ≠ 99 →
      percentDecimalStyle byte = some upper → DecimalPercents byte upper value out →
      PercentConverts heap value byte (out.map FormatFragment.piece)
  | scientific {byte : UInt8} {upper : Bool} {out : Except Error FormatPiece} :
      byte ≠ 115 → byte ≠ 114 → byte ≠ 37 → byte ≠ 99 → percentDecimalStyle byte = none →
      percentScientificStyle byte = some upper → ScientificPercents byte upper value out →
      PercentConverts heap value byte (out.map FormatFragment.piece)
  | general {byte : UInt8} {upper : Bool} {out : Except Error FormatPiece} :
      byte ≠ 115 → byte ≠ 114 → byte ≠ 37 → byte ≠ 99 →
      percentDecimalStyle byte = none → percentScientificStyle byte = none →
      percentGeneralStyle byte = some upper → GeneralPercents byte upper value out →
      PercentConverts heap value byte (out.map FormatFragment.piece)
  | numeric {byte : UInt8} {out : Except Error FormatPiece} :
      byte ≠ 115 → byte ≠ 114 → byte ≠ 37 → byte ≠ 99 →
      percentDecimalStyle byte = none → percentScientificStyle byte = none → percentGeneralStyle byte = none →
      NumericPercents byte value out → PercentConverts heap value byte (out.map FormatFragment.piece)

/-- Use the canonical checked dictionary read, with a separate interpolation
fault on absence. Host mappings are outside the value language. -/
inductive PercentNames (heap : Heap) (rhs : Value) (key : List UInt8) : Except Error Value → Prop where
  | hit {address : Address} {value : Value} {reached : State} :
      rhs = .dict address →
      readDict address (Value.ofStringBytes key.toArray) { heap := heap } = .ok value reached →
      PercentNames heap rhs key (.ok value)
  | miss {address : Address} {missing : Value} {reached : State} :
      rhs = .dict address →
      readDict address (Value.ofStringBytes key.toArray) { heap := heap } = .error (.missingKey missing) reached →
      PercentNames heap rhs key (.error (.percentMissingKey key))
  | fault {address : Address} {error : Error} {reached : State} :
      rhs = .dict address →
      readDict address (Value.ofStringBytes key.toArray) { heap := heap } = .error error reached →
      (∀ missing, error ≠ .missingKey missing) → PercentNames heap rhs key (.error error)
  | unmapped : (∀ address, rhs ≠ .dict address) → PercentNames heap rhs key (.error .percentMapping)

inductive AdvancesPercent (heap : Heap) (rhs : Value) :
    List Value → PercentMode → UInt8 → Except Error PercentTransition → Prop where
  | literal {args : List Value} {byte : UInt8} : byte ≠ 37 →
      AdvancesPercent heap rhs args .literal byte (.ok (args, .literal, some (.piece (.byte byte))))
  | start {args : List Value} :
      AdvancesPercent heap rhs args .literal 37 (.ok (args, .percent, none))
  | escape {args : List Value} :
      AdvancesPercent heap rhs args .percent 37 (.ok (args, .literal, some (.piece (.byte 37))))
  | keyStart {args : List Value} :
      AdvancesPercent heap rhs args .percent 40 (.ok (args, .key [], none))
  | missing {byte : UInt8} : byte ≠ 37 → byte ≠ 40 →
      AdvancesPercent heap rhs [] .percent byte (.error .percentNotEnough)
  | positional {value : Value} {rest : List Value} {byte : UInt8} {out : Except Error FormatFragment} :
      byte ≠ 37 → byte ≠ 40 → PercentConverts heap value byte out →
      AdvancesPercent heap rhs (value :: rest) .percent byte (out.map fun piece => (rest, .literal, some piece))
  | keyByte {args : List Value} {reversed : List UInt8} {byte : UInt8} : byte ≠ 41 →
      AdvancesPercent heap rhs args (.key reversed) byte (.ok (args, .key (byte :: reversed), none))
  | keyEnd {args : List Value} {reversed : List UInt8} {out : Except Error Value} :
      PercentNames heap rhs reversed.reverse out →
      AdvancesPercent heap rhs args (.key reversed) 41 (out.map fun value => (args, .named value, none))
  | named {args : List Value} {value : Value} {byte : UInt8} {out : Except Error FormatFragment} :
      PercentConverts heap value byte out →
      AdvancesPercent heap rhs args (.named value) byte (out.map fun piece => (args.drop 1, .literal, some piece))

inductive FinishesPercent (rhs : Value) : List Value → PercentMode → Except Error Unit → Prop where
  | exhausted : FinishesPercent rhs [] .literal (.ok ())
  | mapping {args : List Value} {address : Address} : rhs = .dict address →
      FinishesPercent rhs args .literal (.ok ())
  | surplus {value : Value} {rest : List Value} :
      (∀ address, rhs ≠ .dict address) → FinishesPercent rhs (value :: rest) .literal (.error .percentTooMany)
  | missing : FinishesPercent rhs [] .percent (.error .percentNotEnough)
  | incomplete {value : Value} {rest : List Value} :
      FinishesPercent rhs (value :: rest) .percent (.error .percentIncomplete)
  | incompleteKey {args : List Value} {reversed : List UInt8} :
      FinishesPercent rhs args (.key reversed) (.error .percentIncompleteKey)
  | incompleteNamed {args : List Value} {value : Value} :
      FinishesPercent rhs args (.named value) (.error .percentIncomplete)

inductive ScansPercent (heap : Heap) (rhs : Value) :
    List UInt8 → List Value → PercentMode → Except Error (List FormatFragment) → Prop where
  | done {args : List Value} {mode : PercentMode} {out : Except Error Unit} :
      FinishesPercent rhs args mode out → ScansPercent heap rhs [] args mode (out.map fun () => [])
  | error {byte : UInt8} {rest : List UInt8} {args : List Value} {mode : PercentMode} {error : Error} :
      AdvancesPercent heap rhs args mode byte (.error error) →
      ScansPercent heap rhs (byte :: rest) args mode (.error error)
  | skip {byte : UInt8} {rest : List UInt8} {args remaining : List Value} {mode next : PercentMode}
      {out : Except Error (List FormatFragment)} :
      AdvancesPercent heap rhs args mode byte (.ok (remaining, next, none)) →
      ScansPercent heap rhs rest remaining next out → ScansPercent heap rhs (byte :: rest) args mode out
  | emit {byte : UInt8} {rest : List UInt8} {args remaining : List Value} {mode next : PercentMode}
      {piece : FormatFragment} {out : Except Error (List FormatFragment)} :
      AdvancesPercent heap rhs args mode byte (.ok (remaining, next, some piece)) →
      ScansPercent heap rhs rest remaining next out → ScansPercent heap rhs (byte :: rest) args mode (out.map (piece :: ·))

inductive PercentArguments (heap : Heap) : Value → Except Error (List Value) → Prop where
  | tuple {address : Address} {out : Except Error (List Value)} :
      heap.tupleFields address = out → PercentArguments heap (.tuple address) out
  | single {value : Value} : (∀ address, value ≠ .tuple address) → PercentArguments heap value (.ok [value])

inductive PercentFormats (heap : Heap) (template : Array UInt8) (rhs : Value) : Except Error Value → Prop where
  | argumentsError {error : Error} : PercentArguments heap rhs (.error error) →
      PercentFormats heap template rhs (.error error)
  | scanError {args : List Value} {error : Error} : PercentArguments heap rhs (.ok args) →
      ScansPercent heap rhs template.toList args .literal (.error error) → PercentFormats heap template rhs (.error error)
  | packed {args : List Value} {pieces : List FormatFragment} {out : Except Error Value} :
      PercentArguments heap rhs (.ok args) → ScansPercent heap rhs template.toList args .literal (.ok pieces) →
      PacksFragments pieces out → PercentFormats heap template rhs out

end Silmaril.Languages.Starlark.Lists
