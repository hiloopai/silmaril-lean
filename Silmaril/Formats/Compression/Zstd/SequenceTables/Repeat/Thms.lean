module

public import Silmaril.Formats.Compression.Zstd.SequenceTables.Repeat.Defs
import Silmaril.Proofs.Formats.Compression.Zstd.SequenceTables.Repeat.Contracts
import Silmaril.Proofs.Formats.Compression.Zstd.SequenceTables.Repeat.Unique
import Silmaril.Proofs.Formats.Compression.Zstd.SequenceTables.Repeat.Complete

public section

namespace Silmaril.Formats.Compression.Zstd.SequenceTables.Repeat

/-- A state may start with no previous tables. -/
theorem empty_valid : State.empty.Valid := by
  simp [State.Valid, State.table, State.empty_previous]

/-- Repeat consumes zero description bytes and requires the previous
    table of the selected alphabet. -/
theorem resolveTable_repeat (prior : State) (alphabet : FseTable.Alphabet) (input : List UInt8) :
    resolveTable prior alphabet 3 input =
      match prior.table alphabet with
      | none => .error (.missingTable alphabet)
      | some table => .ok (table, input) := rfl

/-- Every resolved table has exact description bytes and comes from either
    an independently checked fresh description or the matching prior slot. -/
theorem resolveTable_sound {prior : State} {alphabet : FseTable.Alphabet} {mode : Nat}
    {input rest : List UInt8} {table : Table}
    (success : resolveTable prior alphabet mode input = .ok (table, rest)) :
    ∃ used, input = used ++ rest ∧ SelectionWire prior alphabet mode used rest table :=
  Proofs.Formats.Compression.Zstd.SequenceTables.Repeat.resolveTable_sound success

/-- The wire splits at the exact reverse suffix, with both caps enforced.
    Empty sections preserve state. A positive count proposes precisely
    the three tables selected in this section. -/
theorem resolve_sound {limits : Limits} {prior next : State} {input : List UInt8} {result : Section}
    (success : resolve limits prior input = .ok (result, next)) :
    input.length ≤ limits.inputBytes ∧ result.count ≤ limits.sequences ∧
      SectionWire prior input result ∧ StateUpdate prior result next :=
  Proofs.Formats.Compression.Zstd.SequenceTables.Repeat.resolve_sound success

/-- Each table in a successor state retains fresh wire provenance in
    the correct alphabet, by induction from the empty state. -/
theorem resolve_preserves_valid {limits : Limits} {prior next : State} {input : List UInt8}
    {result : Section} (valid : prior.Valid)
    (success : resolve limits prior input = .ok (result, next)) : next.Valid :=
  Proofs.Formats.Compression.Zstd.SequenceTables.Repeat.resolve_preserves_valid valid success

/-- The section can be passed to a payload reader that requires accepted tables. -/
theorem selected_tables_accepted {prior next : State} {result : Section}
    (update : StateUpdate prior result next) (valid : next.Valid) : result.TablesAccepted :=
  Proofs.Formats.Compression.Zstd.SequenceTables.Repeat.selected_tables_accepted update valid

theorem suffix_exact {prior : State} {input : List UInt8} {result : Section}
    (wire : SectionWire prior input result) :
    input.drop (input.length - result.bitstream.length) = result.bitstream :=
  Proofs.Formats.Compression.Zstd.SequenceTables.Repeat.suffix_exact wire

/-- The sequence-section prefix with Repeat mode is determined by the prior
state and the section bytes: the empty section, or the count, mode byte,
each alphabet's table (predefined, RLE, transmitted, or the prior table for
mode 3) and the reverse bitstream. -/
theorem SectionWire.unique {prior : State} {input : List UInt8} {result result' : Section}
    (wire : SectionWire prior input result) (wire' : SectionWire prior input result') :
    result = result' :=
  Proofs.Formats.Compression.Zstd.SequenceTables.Repeat.Unique.section_unique wire wire'

/-- The proposed next state is determined by the prior state and the
section. -/
theorem StateUpdate.unique {prior next next' : State} {result : Section}
    (update : StateUpdate prior result next) (update' : StateUpdate prior result next') :
    next = next' :=
  Proofs.Formats.Compression.Zstd.SequenceTables.Repeat.Unique.stateUpdate_unique update update'

/-- A fresh description or a reuse of the prior table is resolved exactly. -/
theorem resolveTable_complete {prior : State} {alphabet : FseTable.Alphabet} {mode : Nat}
    {used rest : List UInt8} {table : Table}
    (wire : SelectionWire prior alphabet mode used rest table) :
    resolveTable prior alphabet mode (used ++ rest) = .ok (table, rest) :=
  Proofs.Formats.Compression.Zstd.SequenceTables.Repeat.Complete.resolveTable_complete wire

/-- The stateful resolver accepts every section of the relation within the
byte and count caps, and proposes exactly the successor of `StateUpdate`. -/
theorem resolve_complete {limits : Limits} {prior next : State} {input : List UInt8}
    {result : Section} (wire : SectionWire prior input result)
    (update : StateUpdate prior result next) (inputFits : input.length ≤ limits.inputBytes)
    (countFits : result.count ≤ limits.sequences) :
    resolve limits prior input = .ok (result, next) :=
  Proofs.Formats.Compression.Zstd.SequenceTables.Repeat.Complete.resolve_complete wire update
    inputFits countFits

end Silmaril.Formats.Compression.Zstd.SequenceTables.Repeat
