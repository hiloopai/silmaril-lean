module

public import Silmaril.Languages.Starlark.Functions.Builtins.StringPartition.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.StringSearch.Operational.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists

/-- A hit preserves the separator and specifies both result strings by
their UTF-8 byte slices. Search chooses the extremal occurrence. -/
inductive StringPartitionParts (kind : StringPartition) (receiver : String) :
    Lists.Value → Except Error (String × String × String) → Prop where
  | separatorType {value : Lists.Value} : (∀ text, value ≠ .string text) →
      StringPartitionParts kind receiver value (.error (.stringPartitionSeparatorType kind value))
  | empty : StringPartitionParts kind receiver (.string "") (.error (.emptyPartitionSeparator kind))
  | hit {separator left right : String} {offset : Nat} : separator ≠ "" →
      ByteSearches kind.reverse receiver.toUTF8 separator.toUTF8 (some offset) →
      left.toUTF8 = receiver.toUTF8.extract 0 offset →
      right.toUTF8 = receiver.toUTF8.extract (offset + separator.toUTF8.size) receiver.toUTF8.size →
      StringPartitionParts kind receiver (.string separator) (.ok (left, separator, right))
  | firstMiss {separator : String} : kind = .first → separator ≠ "" →
      ByteSearches false receiver.toUTF8 separator.toUTF8 none →
      StringPartitionParts kind receiver (.string separator) (.ok (receiver, "", ""))
  | lastMiss {separator : String} : kind = .last → separator ≠ "" →
      ByteSearches true receiver.toUTF8 separator.toUTF8 none →
      StringPartitionParts kind receiver (.string separator) (.ok ("", "", receiver))

/-- A successful call adds one tuple at the next address, with its canonical
string key cache. Failure preserves the reached state. -/
inductive StringPartitions (state : State) (kind : StringPartition) (receiver : String)
    (separator : Lists.Value) : Outcome Lists.Value → Prop where
  | failed {error : Error} : StringPartitionParts kind receiver separator (.error error) →
      StringPartitions state kind receiver separator (.error error state)
  | allocated {left middle right : String} :
      StringPartitionParts kind receiver separator (.ok (left, middle, right)) →
      StringPartitions state kind receiver separator (.ok (.tuple state.heap.size)
        { state with heap := state.heap.push ⟨.tuple [.string left, .string middle, .string right]
            (some [.openTuple, .string left, .string middle, .string right, .closeTuple]), false⟩ })

end Silmaril.Languages.Starlark.Functions.Builtins
