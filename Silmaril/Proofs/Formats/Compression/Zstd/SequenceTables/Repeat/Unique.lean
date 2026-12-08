module

public import Silmaril.Formats.Compression.Zstd.SequenceTables.Repeat.Defs
import Silmaril.Formats.Compression.Zstd.SequenceTables.Thms

public section

/-! With Repeat mode, the sequence-section prefix is still determined by the
prior state and its bytes, and so is the proposed next state. -/

namespace Silmaril.Proofs.Formats.Compression.Zstd.SequenceTables.Repeat.Unique

open Silmaril.Formats.Compression.Zstd
open Silmaril.Formats.Compression.Zstd.SequenceTables
open Silmaril.Formats.Compression.Zstd.SequenceTables.Repeat

theorem selection_unique {prior : State} {alphabet : FseTable.Alphabet} {mode : Nat}
    {used used' rest rest' : List UInt8} {table table' : Table}
    (wire : SelectionWire prior alphabet mode used rest table)
    (wire' : SelectionWire prior alphabet mode used' rest' table')
    (same : used ++ rest = used' ++ rest') :
    used = used' ∧ rest = rest' ∧ table = table' := by
  cases wire with
  | fresh fresh =>
    cases wire' with
    | fresh fresh' => exact TableWire.unique fresh fresh' same
    | reuse _ => cases fresh
  | reuse held =>
    cases wire' with
    | fresh fresh' => cases fresh'
    | reuse held' =>
      simp only [List.nil_append] at same
      rw [held] at held'
      exact ⟨rfl, same, Option.some.inj held'⟩

theorem section_unique {prior : State} {input : List UInt8} {result result' : Section}
    (wire : SectionWire prior input result) (wire' : SectionWire prior input result') :
    result = result' :=
  SectionLayout.unique_of (relation := SelectionWire prior)
    (fun _ _ _ _ _ _ _ _ selection selection' same =>
    selection_unique selection selection' same) wire wire'

theorem stateUpdate_unique {prior next next' : State} {result : Section}
    (update : StateUpdate prior result next) (update' : StateUpdate prior result next') :
    next = next' := by
  cases result with
  | empty => exact update.trans update'.symm
  | coded _ _ _ => exact State.eq_of_previous (update.trans update'.symm)

end Silmaril.Proofs.Formats.Compression.Zstd.SequenceTables.Repeat.Unique
