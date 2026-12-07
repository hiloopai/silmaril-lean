module

public import Silmaril.Languages.Starlark.Lists.Core.Defs
public import Silmaril.Languages.Starlark.Lists.BinaryConcat.Defs
public import Silmaril.Languages.Starlark.Lists.BinaryRepeat.Defs
public import Silmaril.Languages.Starlark.Lists.PercentFormat.Defs
public import Silmaril.Languages.Starlark.Lists.GoSet.Difference.Defs
public import Silmaril.Languages.Starlark.Lists.GoSet.Intersection.Defs
public import Silmaril.Languages.Starlark.Lists.GoSet.SymmetricDifference.Defs
public import Silmaril.Languages.Starlark.Lists.GoSet.Union.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Lists

/-- Recognize interpolation on evaluated operands. Numeric modulo goes
through the ordinary binary arithmetic path. -/
def percentOperands : BinaryOp → List Value → Option (Array UInt8 × Value)
  | .mod, [.string text, rhs] => some (text.toUTF8.data, rhs)
  | .mod, [.rawString text, rhs] => some (text.bytes, rhs)
  | _, _ => none

/-- The ordinary subtraction route is exact-set only; no iterable coercion. -/
def setMinusOperands : BinaryOp → List Value → Option (Address × Address)
  | .sub, [.set left, .set right] => some (left, right)
  | _, _ => none

/-- Ordinary `|` reaches set union only on two exact set operands. -/
def setPipeOperands : BinaryOp → List Value → Option (Address × Address)
  | .bitOr, [.set left, .set right] => some (left, right)
  | _, _ => none

/-- Ordinary `&` reaches set intersection only on two exact set operands. -/
def setAmpOperands : BinaryOp → List Value → Option (Address × Address)
  | .bitAnd, [.set left, .set right] => some (left, right)
  | _, _ => none

/-- Ordinary `^` reaches set symmetric difference only on two exact sets. -/
def setXorOperands : BinaryOp → List Value → Option (Address × Address)
  | .bitXor, [.set left, .set right] => some (left, right)
  | _, _ => none

/-- Concatenate a string containing raw fragments; the joined bytes may
once again form valid UTF-8. Check size before appending. -/
def concatenateStringBytes (left right : Array UInt8) : Meaning Value := fromExcept do
  checkSequenceSize (left.size + right.size)
  return Value.ofStringBytes (left ++ right)

/-- The heap expression route also admits sequence operations. Immutable
sequence augmentation calls these same checked primitives after operand evaluation. -/
def ScalarOp.apply : ScalarOp → List Value → Meaning Value
  | .select selector, operands => selector.select operands
  | .binary .mod, [.string text, right] =>
    percentAt text.toUTF8.data right
  | .binary .mod, [.rawString text, right] =>
    percentAt text.bytes right
  | .binary .bitOr, [.dict left, .dict right] => unionDict left right
  | .binary .bitOr, [.set left, .set right] => GoSet.unionAt left (some (.set right))
  | .binary .bitAnd, [.set left, .set right] => GoSet.intersectionAt left (.set right)
  | .binary .bitXor, [.set left, .set right] => GoSet.symmetricDifferenceAt left (.set right)
  | .binary .sub, [.set left, .set right] => GoSet.differenceAt left (.set right)
  | .binary .add, [.bytes left, .bytes right] => BinaryConcat.join left right
  | .binary .add, [.bytes _, .string _] | .binary .add, [.bytes _, .rawString _] =>
    throw (.bytesTextAdd .bytesLeft)
  | .binary .add, [.string _, .bytes _] | .binary .add, [.rawString _, .bytes _] =>
    throw (.bytesTextAdd .bytesRight)
  | .binary .add, [.string left, .string right] => do
    fromExcept (checkSequenceSize (left.utf8ByteSize + right.utf8ByteSize))
    pure (.string (left ++ right))
  | .binary .add, [.rawString left, .rawString right] => concatenateStringBytes left.bytes right.bytes
  | .binary .add, [.rawString left, .string right] => concatenateStringBytes left.bytes right.toUTF8.data
  | .binary .add, [.string left, .rawString right] => concatenateStringBytes left.toUTF8.data right.bytes
  | .binary .add, [.list left, .list right] =>
    concatenateContainers listElements allocate left right
  | .binary .add, [.tuple left, .tuple right] =>
    concatenateContainers tupleElements allocateTuple left right
  | .binary .mul, [.bytes payload, .scalar (.int count)]
  | .binary .mul, [.scalar (.int count), .bytes payload] => BinaryRepeat.copy payload count
  | .binary .mul, [.string text, .scalar (.int count)]
  | .binary .mul, [.scalar (.int count), .string text] => do
    let copies ← fromExcept (checkedRepeatCount text.utf8ByteSize count)
    pure (.string (if copies = 0 then "" else String.ofList (repeatFields text.toList copies)))
  | .binary .mul, [.list address, .scalar (.int count)]
  | .binary .mul, [.scalar (.int count), .list address] =>
    repeatContainer listElements allocate address count
  | .binary .mul, [.tuple address, .scalar (.int count)]
  | .binary .mul, [.scalar (.int count), .tuple address] =>
    repeatContainer tupleElements allocateTuple address count
  | .unary op, operands =>
    fromExcept (((evalUnary op operands).map Value.scalar).mapError Error.scalarOperation)
  | .binary op, operands =>
    fromExcept (((evalBinary op operands).map Value.scalar).mapError Error.scalarOperation)

end Silmaril.Languages.Starlark.Lists
