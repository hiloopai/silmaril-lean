module

public import Silmaril.Languages.Starlark.Functions.Builtins.StringSearch.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists

/-- Search the full receiver. Validate the output bytes before allocating a
tuple. The UTF-8 boundary theorem guarantees both decodes for admitted inputs. -/
def stringPartitionParts (kind : StringPartition) (receiver : String) (separator : Lists.Value) :
    Except Error (String × String × String) := do
  let .string separator := separator | throw (.stringPartitionSeparatorType kind separator)
  if separator = "" then throw (.emptyPartitionSeparator kind)
  let bytes := receiver.toUTF8
  let needle := separator.toUTF8
  match byteSearch kind.reverse bytes needle with
  | none => return if kind.reverse then ("", "", receiver) else (receiver, "", "")
  | some offset =>
    let some left := String.fromUTF8? (bytes.extract 0 offset) | throw (.invalidPartitionUTF8 kind)
    let some right := String.fromUTF8? (bytes.extract (offset + needle.size) bytes.size)
      | throw (.invalidPartitionUTF8 kind)
    return (left, separator, right)

def stringPartitionAt (kind : StringPartition) (receiver : String) (separator : Lists.Value) :
    Meaning Lists.Value := do
  let (left, middle, right) ← fromExcept (stringPartitionParts kind receiver separator)
  allocateTuple [.string left, .string middle, .string right]

end Silmaril.Languages.Starlark.Functions.Builtins
