module

public import Silmaril.Formats.Compression.Zstd.SequenceDecode.Defs
import Silmaril.Proofs.Formats.Compression.Zstd.SequenceDecode.Unique
import Silmaril.Proofs.Formats.Compression.Zstd.SequenceDecode.Contracts
import Silmaril.Proofs.Formats.Compression.Zstd.SequenceDecode.Complete

public section

namespace Silmaril.Formats.Compression.Zstd.SequenceDecode

/-- The exact resolved suffix has the RFC end marker and ordered initial
    states. Every command accounts for its symbols and extra bits. Updates
    occur only between commands, with all accessed and next states in range.
    The final command exhausts the stream. -/
theorem readResolved_sound {input : List UInt8} {resolvedSection : SequenceTables.Section} {commands : List Sequence.Command}
    (wire : SequenceTables.SectionWire input resolvedSection)
    (success : Internal.readResolved resolvedSection = .ok commands) :
    PayloadWire resolvedSection commands :=
  Proofs.Formats.Compression.Zstd.SequenceDecode.readResolved_sound wire success

/-- Accepted tables, including tables carried forward by Repeat, suffice
    for the same reverse-stream soundness contract. -/
theorem readResolved_of_accepted {resolvedSection : SequenceTables.Section} {commands : List Sequence.Command}
    (accepted : resolvedSection.TablesAccepted) (success : readResolved resolvedSection = .ok commands) :
    PayloadWire resolvedSection commands :=
  Proofs.Formats.Compression.Zstd.SequenceDecode.readResolved_of_accepted accepted success

/-- An exact section decodes to precisely its declared number of commands,
    satisfying the caller's limits and the complete prefix and payload relations. -/
theorem decode_sound {limits : SequenceTables.Limits} {input : List UInt8} {commands : List Sequence.Command}
    (success : decode limits input = .ok commands) :
    input.length ≤ limits.inputBytes ∧ commands.length ≤ limits.sequences ∧
      ∃ resolvedSection, SequenceTables.SectionWire input resolvedSection ∧ PayloadWire resolvedSection commands ∧
        commands.length = resolvedSection.count :=
  Proofs.Formats.Compression.Zstd.SequenceDecode.decode_sound success

/-- A fixed section's reverse FSE payload decodes to at most one command
list: the stream start, initial states, rows, extra bits and state
transitions are all determined, and the section fixes the count. -/
theorem PayloadWire.unique {resolved : SequenceTables.Section}
    {commands commands' : List Sequence.Command}
    (wire : PayloadWire resolved commands) (wire' : PayloadWire resolved commands') :
    commands = commands' :=
  Proofs.Formats.Compression.Zstd.SequenceDecode.Unique.payload_unique wire wire'

/-- Completeness of the resolved reader: every payload of the relation is
read, to exactly its commands. No reader cap is needed beyond the relation:
the section fixes the count, and the relation fixes the end marker, the
initial states, every row, extra-bit and transition field, and the terminal
consumption. -/
theorem readResolved_complete {resolved : SequenceTables.Section}
    {commands : List Sequence.Command} (wire : PayloadWire resolved commands) :
    readResolved resolved = .ok commands :=
  Proofs.Formats.Compression.Zstd.SequenceDecode.Complete.readResolved_complete wire

end Silmaril.Formats.Compression.Zstd.SequenceDecode
