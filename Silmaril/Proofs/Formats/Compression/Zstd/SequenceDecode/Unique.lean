module

public import Silmaril.Formats.Compression.Zstd.SequenceDecode.Defs
import Silmaril.Formats.Compression.Zstd.ReverseBits.Thms

public section

/-! The reverse FSE sequence payload of a fixed section decodes to at most
one command list. -/

namespace Silmaril.Proofs.Formats.Compression.Zstd.SequenceDecode.Unique

open Silmaril.Formats.Compression
open Silmaril.Formats.Compression.Zstd
open Silmaril.Formats.Compression.Zstd.SequenceDecode
open SequenceTables (Tables Table)

theorem field_unique {width value value' : Nat} {before after after' : List Bit}
    (field : Field width value before after) (field' : Field width value' before after') :
    value = value' ∧ after = after' := by
  obtain ⟨bits, rfl, length, rfl⟩ := field
  obtain ⟨bits', same, length', rfl⟩ := field'
  obtain ⟨rfl, rfl⟩ := List.append_inj same (length.trans length'.symm)
  exact ⟨rfl, rfl⟩

theorem three_unique {widths values values' : Nat × Nat × Nat} {before after after' : List Bit}
    (three : ThreeFields widths values before after)
    (three' : ThreeFields widths values' before after') :
    values = values' ∧ after = after' := by
  obtain ⟨middle, next, f1, f2, f3⟩ := three
  obtain ⟨middle', next', g1, g2, g3⟩ := three'
  obtain ⟨v1, rfl⟩ := field_unique f1 g1
  obtain ⟨v2, rfl⟩ := field_unique f2 g2
  obtain ⟨v3, rfl⟩ := field_unique f3 g3
  obtain ⟨a, b, c⟩ := values
  obtain ⟨a', b', c'⟩ := values'
  simp only at v1 v2 v3
  subst v1 v2 v3
  exact ⟨rfl, rfl⟩

theorem init_unique {tables : Tables} {before after after' : List Bit} {states states' : States}
    (init : InitWire tables before states after) (init' : InitWire tables before states' after') :
    states = states' ∧ after = after' := by
  obtain ⟨same, rfl⟩ := three_unique init.1 init'.1
  obtain ⟨a, b, c⟩ := states
  obtain ⟨a', b', c'⟩ := states'
  simp only [Prod.mk.injEq] at same
  obtain ⟨rfl, rfl, rfl⟩ := same
  exact ⟨rfl, rfl⟩

theorem row_unique {alphabet : FseTable.Alphabet} {table : Table} {state : Nat}
    {row row' : FseTable.Row} (wire : RowWire alphabet table state row)
    (wire' : RowWire alphabet table state row') : row = row' :=
  Option.some.inj (wire.selected.symm.trans wire'.selected)

theorem rows_unique {tables : Tables} {states : States} {rows rows' : Rows}
    (wire : RowsWire tables states rows) (wire' : RowsWire tables states rows') : rows = rows' := by
  have h1 := row_unique wire.literalLength wire'.literalLength
  have h2 := row_unique wire.offset wire'.offset
  have h3 := row_unique wire.matchLength wire'.matchLength
  obtain ⟨a, b, c⟩ := rows
  obtain ⟨a', b', c'⟩ := rows'
  simp only at h1 h2 h3
  rw [h1, h2, h3]

theorem extra_unique {rows : Rows} {before after after' : List Bit}
    {command command' : Sequence.Command} (extra : ExtraWire rows before after command)
    (extra' : ExtraWire rows before after' command') : command = command' ∧ after = after' := by
  obtain ⟨literal, offset, matched, hl, ho, hm, ll, ofc, ml, three, rfl⟩ := extra
  obtain ⟨literal', offset', matched', hl', ho', hm', ll', ofc', ml', three', rfl⟩ := extra'
  rw [hl] at hl'; rw [ho] at ho'; rw [hm] at hm'
  cases Option.some.inj hl'; cases Option.some.inj ho'; cases Option.some.inj hm'
  obtain ⟨same, rfl⟩ := three_unique three three'
  simp only [Prod.mk.injEq] at same
  obtain ⟨rfl, rfl, rfl⟩ := same
  exact ⟨rfl, rfl⟩

theorem next_unique {tables : Tables} {rows : Rows} {before after after' : List Bit}
    {states states' : States} (next : NextWire tables rows before states after)
    (next' : NextWire tables rows before states' after') : states = states' ∧ after = after' := by
  obtain ⟨ll, ofc, ml, three, rfl, _⟩ := next
  obtain ⟨ll', ofc', ml', three', rfl, _⟩ := next'
  obtain ⟨same, rfl⟩ := three_unique three three'
  simp only [Prod.mk.injEq] at same
  obtain ⟨rfl, rfl, rfl⟩ := same
  exact ⟨rfl, rfl⟩

/-- For a fixed command count, the command stream decodes one way. -/
theorem commands_unique {tables : Tables} :
    ∀ {states : States} {bits : List Bit} {commands commands' : List Sequence.Command},
      CommandsWire tables states bits commands → CommandsWire tables states bits commands' →
      commands.length = commands'.length → commands = commands'
  | _, _, _, _, .done _, .done _, _ => rfl
  | _, _, _, _, .last rows extra, .last rows' extra', _ => by
    have := rows_unique rows rows'
    subst this
    rw [(extra_unique extra extra').1]
  | _, _, _, _, .more rows extra next rest, .more rows' extra' next' rest', lengths => by
    have := rows_unique rows rows'
    subst this
    obtain ⟨rfl, rfl⟩ := extra_unique extra extra'
    obtain ⟨rfl, rfl⟩ := next_unique next next'
    have tails := commands_unique rest rest' (by simpa using lengths)
    simp only [List.cons.injEq] at tails
    rw [tails.1, tails.2]
  | _, _, _, _, .done _, .last _ _, lengths => by simp at lengths
  | _, _, _, _, .done _, .more _ _ _ _, lengths => by simp at lengths
  | _, _, _, _, .last _ _, .done _, lengths => by simp at lengths
  | _, _, _, _, .last _ _, .more _ _ _ _, lengths => by simp at lengths
  | _, _, _, _, .more _ _ _ _, .done _, lengths => by simp at lengths
  | _, _, _, _, .more _ _ _ _, .last _ _, lengths => by simp at lengths

/-- A fixed section's payload decodes to at most one command list. -/
theorem payload_unique {resolved : SequenceTables.Section}
    {commands commands' : List Sequence.Command}
    (wire : PayloadWire resolved commands) (wire' : PayloadWire resolved commands') :
    commands = commands' := by
  cases wire with
  | empty => cases wire'; rfl
  | coded length start init stream =>
    cases wire' with
    | coded length' start' init' stream' =>
      have := ReverseBits.StartWire.unique start start'
      subst this
      obtain ⟨rfl, rfl⟩ := init_unique init init'
      exact commands_unique stream stream' (length.trans length'.symm)

end Silmaril.Proofs.Formats.Compression.Zstd.SequenceDecode.Unique
