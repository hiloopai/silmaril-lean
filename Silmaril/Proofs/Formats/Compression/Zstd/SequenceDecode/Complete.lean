module

public import Silmaril.Formats.Compression.Zstd.SequenceDecode.Defs
import Silmaril.Formats.Compression.Zstd.ReverseBits.Thms

public section

/-! Completeness of the resolved sequence reader: every payload of
`PayloadWire` is read, to exactly its commands. The reader has no cap beyond
the relation: the section fixes the count, and the relation fixes the end
marker, every field and the terminal consumption. -/

namespace Silmaril.Proofs.Formats.Compression.Zstd.SequenceDecode.Complete

open Silmaril.Formats.Compression
open Silmaril.Formats.Compression.Zstd
open Silmaril.Formats.Compression.Zstd.SequenceDecode
open Silmaril.Formats.Compression.Zstd.SequenceDecode.Internal
open Silmaril.Formats.Compression.Zstd.ReverseBits (Cursor)
open Silmaril.Formats.Compression.Zstd.SequenceTables (Tables)

private theorem field_complete {cursor : Cursor} {width value : Nat} {after : List Bit}
    (field : Field width value cursor.bits after) :
    ∃ rest, ReverseBits.read width cursor = some (value, rest) ∧ rest.bits = after := by
  obtain ⟨bits, shape, length, rfl⟩ := field
  obtain ⟨rest, read, restBits⟩ := ReverseBits.read_complete shape
  exact ⟨rest, length ▸ read, restBits⟩

private theorem three_complete {cursor : Cursor} {first second third : Nat}
    {values : Nat × Nat × Nat} {after : List Bit}
    (fields : ThreeFields (first, second, third) values cursor.bits after) :
    ∃ rest, readThree first second third cursor = some (values, rest) ∧ rest.bits = after := by
  obtain ⟨a, b, c⟩ := values
  obtain ⟨middle, next, fa, fb, fc⟩ := fields
  obtain ⟨r₁, read₁, bits₁⟩ := field_complete fa
  obtain ⟨r₂, read₂, bits₂⟩ := field_complete (cursor := r₁) (bits₁ ▸ fb)
  obtain ⟨r₃, read₃, bits₃⟩ := field_complete (cursor := r₂) (bits₂ ▸ fc)
  exact ⟨r₃, by simp [readThree, read₁, read₂, read₃, bind, Option.bind, pure], bits₃⟩

private theorem rows_complete {tables : Tables} {states : States} {rows : Rows}
    (wire : RowsWire tables states rows) : selectRows tables states = some rows := by
  simp [selectRows, wire.literalLength.selected, wire.offset.selected,
    wire.matchLength.selected, bind, Option.bind, pure]

private theorem extra_complete {rows : Rows} {cursor : Cursor} {after : List Bit}
    {command : Sequence.Command} (wire : ExtraWire rows cursor.bits after command) :
    ∃ rest, readExtra rows cursor = .ok (command, rest) ∧ rest.bits = after := by
  obtain ⟨literal, offset, matched, hl, ho, hm, ll, ofc, ml, fields, rfl⟩ := wire
  obtain ⟨rest, read, bits⟩ := three_complete fields
  exact ⟨rest, by simp [readExtra, hl, ho, hm, read, pure, Except.pure], bits⟩

private theorem next_complete {tables : Tables} {rows : Rows} {cursor : Cursor}
    {next : States} {after : List Bit} (wire : NextWire tables rows cursor.bits next after) :
    ∃ rest, advance rows cursor = some (next, rest) ∧ rest.bits = after := by
  obtain ⟨ll, ofc, ml, fields, rfl, _⟩ := wire
  obtain ⟨rest, read, bits⟩ := three_complete fields
  exact ⟨rest, by simp [advance, read, bind, Option.bind, pure], bits⟩

private theorem commands_complete {tables : Tables} {states : States} {bits : List Bit}
    {commands : List Sequence.Command} (wire : CommandsWire tables states bits commands) :
    ∀ {cursor : Cursor}, cursor.bits = bits → ∀ (acc : List Sequence.Command),
      readCommands tables commands.length states cursor acc = .ok (acc.reverse ++ commands) := by
  induction wire with
  | done states =>
    intro cursor empty acc
    have : cursor.isEmpty = true := (ReverseBits.isEmpty_iff cursor).2 empty
    simp [readCommands, this]
  | last rowsWire extraWire =>
    intro cursor shape acc
    obtain ⟨rest, read, restBits⟩ := extra_complete (shape ▸ extraWire)
    have empty : rest.isEmpty = true := (ReverseBits.isEmpty_iff rest).2 restBits
    simp [readCommands, rows_complete rowsWire, read, empty, bind, Except.bind]
  | @more states next rows bits afterExtra afterNext command nextCommand tail rowsWire extraWire
      nextWire _ ih =>
    intro cursor shape acc
    obtain ⟨middle, read, middleBits⟩ := extra_complete (shape ▸ extraWire)
    obtain ⟨rest, advanced, restBits⟩ := next_complete (middleBits ▸ nextWire)
    have rest' := ih restBits (command :: acc)
    simp only [List.length_cons] at rest' ⊢
    rw [readCommands]
    simp only [rows_complete rowsWire, read, advanced, Nat.add_one_ne_zero, ite_false, bind,
      Except.bind, rest']
    simp

/-- Every payload of the relation is read, to exactly its commands. -/
theorem readResolved_complete {resolved : SequenceTables.Section}
    {commands : List Sequence.Command} (wire : PayloadWire resolved commands) :
    Internal.readResolved resolved = .ok commands := by
  cases wire with
  | empty => rfl
  | coded count start init commandsWire =>
    subst count
    obtain ⟨⟨fields, _⟩⟩ := And.intro init trivial
    obtain ⟨rest, read, restBits⟩ := three_complete fields
    have started := ReverseBits.start_complete start
    have decoded := commands_complete commandsWire restBits []
    simp [Internal.readResolved, started, readInitial, read, bind, Option.bind, pure, decoded]

end Silmaril.Proofs.Formats.Compression.Zstd.SequenceDecode.Complete
