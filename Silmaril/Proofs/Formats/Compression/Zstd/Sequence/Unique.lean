module

public import Silmaril.Formats.Compression.Zstd.Sequence.Defs
import Init.Omega

public section

/-! Executing a fixed command list from fixed history, literals and repeat
offsets has at most one result. -/

namespace Silmaril.Proofs.Formats.Compression.Zstd.Sequence.Unique

open Silmaril.Formats.Compression.Zstd.Sequence

theorem offset_unique {offsets next next' : RepeatOffsets}
    {literalLength value distance distance' : Nat}
    (wire : OffsetWire offsets literalLength value distance next)
    (wire' : OffsetWire offsets literalLength value distance' next') :
    distance = distance' ∧ next = next' := by
  cases wire <;> cases wire' <;> first | exact ⟨rfl, rfl⟩ | omega | simp_all

theorem match_unique {distance : Nat} :
    ∀ {history bytes bytes' : List UInt8}, MatchWire distance history bytes →
      MatchWire distance history bytes' → bytes.length = bytes'.length → bytes = bytes'
  | _, _, _, .nil _, .nil _, _ => rfl
  | _, _, _, .nil _, .cons _ _ _ _, lengths => by simp at lengths
  | _, _, _, .cons _ _ _ _, .nil _, lengths => by simp at lengths
  | _, _, _, .cons _ _ byte rest, .cons _ _ byte' rest', lengths => by
    rw [byte] at byte'
    cases Option.some.inj byte'
    rw [match_unique rest rest' (by simpa using lengths)]

theorem step_unique {window : Nat} {command : Command} {history literals : List UInt8}
    {offsets next next' : RepeatOffsets} {bytes bytes' suffix suffix' : List UInt8}
    (step : StepWire window command history literals offsets bytes suffix next)
    (step' : StepWire window command history literals offsets bytes' suffix' next') :
    bytes = bytes' ∧ suffix = suffix' ∧ next = next' := by
  obtain ⟨taken, matched, distance, split, takenLength, offset, _, _, _, _, matchedLength,
    matching, rfl⟩ := step
  obtain ⟨taken', matched', distance', split', takenLength', offset', _, _, _, _, matchedLength',
    matching', rfl⟩ := step'
  obtain ⟨rfl, rfl⟩ :=
    List.append_inj (split.symm.trans split') (takenLength.trans takenLength'.symm)
  obtain ⟨rfl, rfl⟩ := offset_unique offset offset'
  rw [match_unique matching matching' (matchedLength.trans matchedLength'.symm)]
  exact ⟨rfl, rfl, rfl⟩

theorem runs_unique {window : Nat} :
    ∀ {commands : List Command} {history literals : List UInt8} {offsets next next' : RepeatOffsets}
      {bytes bytes' suffix suffix' : List UInt8},
      Runs window commands history literals offsets bytes suffix next →
      Runs window commands history literals offsets bytes' suffix' next' →
      bytes = bytes' ∧ suffix = suffix' ∧ next = next'
  | _, _, _, _, _, _, _, _, _, _, .nil _ _ _, .nil _ _ _ => ⟨rfl, rfl, rfl⟩
  | _, _, _, _, _, _, _, _, _, _, .cons step rest, .cons step' rest' => by
    obtain ⟨rfl, rfl, rfl⟩ := step_unique step step'
    obtain ⟨rfl, rfl, rfl⟩ := runs_unique rest rest'
    exact ⟨rfl, rfl, rfl⟩

end Silmaril.Proofs.Formats.Compression.Zstd.Sequence.Unique
