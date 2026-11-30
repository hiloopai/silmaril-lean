module

public import Silmaril.Servers.Redis.Wire.Defs
import Silmaril.Servers.Redis.Resp.Thms

public section

namespace Silmaril.Proofs.Servers.Redis.Wire

open Silmaril.Servers.Redis
open Silmaril.Servers.Redis.Wire

namespace Inline

open Wire.Inline
open Wire.Inline.Grammar
open Wire.Inline.Internal

private theorem splitArgs_iff (mode : Mode) (bytes arg : Bytes) (args argv : List Bytes) :
    splitArgs mode bytes arg args = some argv ↔
      ∃ decoded, Arguments mode bytes arg.reverse decoded ∧ argv = args.reverse ++ decoded := by
  rw [splitArgs.eq_def]
  cases bytes with
  | nil =>
    cases mode with
    | between =>
      constructor
      · by_cases empty : arg = []
        · subst arg
          intro h
          exact ⟨[], .endBetween, by simpa using h.symm⟩
        · simp [empty]
      · rintro ⟨decoded, h, rfl⟩
        generalize eq : arg.reverse = current at h
        cases h
        simp [List.reverse_eq_nil_iff.mp eq]
    | bare =>
      simp only [List.reverse_cons, Option.some.injEq]
      constructor
      · intro h
        exact ⟨[arg.reverse], .endBare, h.symm⟩
      · rintro ⟨decoded, h, rfl⟩
        cases h
        rfl
    | single =>
      simp only [reduceCtorEq, false_iff]
      rintro ⟨decoded, h, _⟩
      cases h
    | double =>
      simp only [reduceCtorEq, false_iff]
      rintro ⟨decoded, h, _⟩
      cases h
  | cons byte tail =>
    cases step : action mode byte tail <;> simp only [step]
    case advance next =>
      rw [splitArgs_iff next tail arg args argv]
      constructor
      · rintro ⟨decoded, h, rfl⟩
        exact ⟨decoded, .advance step h, rfl⟩
      · rintro ⟨decoded, h, rfl⟩
        cases h <;> simp_all
    case emit next value skip =>
      rw [splitArgs_iff next (tail.drop skip) (value :: arg) args argv, List.reverse_cons]
      constructor
      · rintro ⟨decoded, h, rfl⟩
        exact ⟨decoded, .emit step h, rfl⟩
      · rintro ⟨decoded, h, rfl⟩
        cases h <;> simp_all
    case finish =>
      rw [splitArgs_iff .between tail [] (arg.reverse :: args) argv]
      simp only [List.reverse_nil, List.reverse_cons, List.append_assoc,
        List.singleton_append]
      constructor
      · rintro ⟨decoded, h, rfl⟩
        exact ⟨arg.reverse :: decoded, .finish step h, rfl⟩
      · rintro ⟨decoded, h, rfl⟩
        cases h <;> simp_all
    case reject =>
      simp only [reduceCtorEq, false_iff]
      rintro ⟨decoded, h, _⟩
      cases h <;> simp_all
termination_by bytes.length
decreasing_by all_goals simp [List.length_drop] <;> omega

private theorem splitLine_iff (line : Bytes) (argv : List Bytes) :
    splitArgs .between (stripCR line) [] [] = some argv ↔
      Arguments .between (stripCR line) [] argv := by
  simp [splitArgs_iff]

theorem readFrame_iff (bytes : Bytes) (argv : List Bytes) (rest : Bytes) :
    Inline.readFrame bytes = .ok (argv, rest) ↔
      ∃ wire, Inline.Frame wire argv ∧ bytes = wire ++ rest := by
  constructor
  · intro read
    dsimp only [Inline.readFrame] at read
    split at read
    · contradiction
    · rename_i size
      split at read
      · contradiction
      · rename_i byte suffix splitAt
        split at read
        · rename_i lf
          subst byte
          split at read
          · rename_i decoded decode
            cases read
            refine ⟨_, ⟨_, ⟨Nat.le_of_not_gt size, List.all_eq_true.mp List.all_takeWhile⟩,
              (splitLine_iff ..).mp decode, rfl⟩, ?_⟩
            rw [List.append_assoc, List.singleton_append, ← splitAt,
              List.takeWhile_append_dropWhile]
          · cases read
        · cases read
  · rintro ⟨wire, ⟨line, ⟨size, raw⟩, decode, rfl⟩, rfl⟩
    have lf : ¬ isLineByte 0x0a := by decide
    simp [Inline.readFrame, List.append_assoc, List.takeWhile_append_of_pos raw,
      List.dropWhile_append_of_pos raw, lf, Nat.not_lt.mpr size, (splitLine_iff ..).mpr decode]

theorem readFrame_incomplete_iff (bytes : Bytes) :
    Inline.readFrame bytes = .error .incomplete ↔ LinePrefix bytes := by
  constructor
  · intro read
    dsimp only [Inline.readFrame] at read
    split at read
    · cases read
    · rename_i size
      split at read
      · rename_i suffix
        have all : bytes.takeWhile isLineByte = bytes := by
          simpa [suffix] using (List.takeWhile_append_dropWhile (p := isLineByte) (l := bytes))
        exact ⟨all ▸ Nat.le_of_not_gt size, all ▸ List.all_eq_true.mp List.all_takeWhile⟩
      · split at read
        · split at read <;> cases read
        · cases read
  · rintro ⟨size, raw⟩
    have take : bytes.takeWhile isLineByte = bytes := by
      simpa using List.takeWhile_append_of_pos (l₂ := []) raw
    have drop : bytes.dropWhile isLineByte = [] := by
      simpa using List.dropWhile_append_of_pos (l₂ := []) raw
    simp [Inline.readFrame, take, drop, Nat.not_lt.mpr size]

theorem readFrame_invalid_iff (bytes : Bytes) :
    Inline.readFrame bytes = .error .invalid ↔
      ¬ LinePrefix bytes ∧ ¬ ∃ wire argv rest, Inline.Frame wire argv ∧ bytes = wire ++ rest := by
  constructor
  · intro read
    refine ⟨fun isPrefix => ?_, ?_⟩
    · have incomplete := (readFrame_incomplete_iff bytes).mpr isPrefix
      rw [read] at incomplete
      cases incomplete
    · rintro ⟨wire, argv, rest, frame, splitAt⟩
      have success := (readFrame_iff bytes argv rest).mpr ⟨wire, frame, splitAt⟩
      rw [read] at success
      cases success
  · rintro ⟨noPrefix, noFrame⟩
    cases read : Inline.readFrame bytes with
    | error error =>
      cases error with
      | incomplete => exact (noPrefix ((readFrame_incomplete_iff bytes).mp read)).elim
      | invalid => rfl
    | ok result =>
      obtain ⟨argv, rest⟩ := result
      obtain ⟨wire, frame, splitAt⟩ := (readFrame_iff bytes argv rest).mp read
      exact (noFrame ⟨wire, argv, rest, frame, splitAt⟩).elim

end Inline

private theorem head_append {wire : Bytes} (nonempty : wire ≠ []) (rest : Bytes) :
    (wire ++ rest).head? = wire.head? := by
  cases wire with
  | nil => exact (nonempty rfl).elim
  | cons => rfl

private theorem inline_nonempty {wire : Bytes} {argv : List Bytes}
    (h : Wire.Inline.Frame wire argv) : wire ≠ [] := by
  obtain ⟨line, _, _, rfl⟩ := h
  simp

private theorem multibulk_head {maxBulkLen : Nat} {wire : Bytes} {argv : List Bytes}
    (h : Resp.FrameAt maxBulkLen wire argv) : wire.head? = some 0x2a := by
  obtain ⟨line, body, _, _, rfl⟩ := h
  rfl

theorem readFrameAt_iff (maxBulkLen : Nat) (bytes : Bytes) (argv : List Bytes) (rest : Bytes) :
    Wire.readFrameAt maxBulkLen bytes = .ok (argv, rest) ↔
      ∃ wire, Wire.FrameAt maxBulkLen wire argv ∧ bytes = wire ++ rest := by
  unfold Wire.readFrameAt
  constructor
  · split
    · rename_i first
      intro read
      obtain ⟨wire, frame, rfl⟩ := (Resp.readFrameAt_iff ..).mp read
      exact ⟨wire, by simpa [Wire.FrameAt, multibulk_head frame] using frame, rfl⟩
    · rename_i first
      intro read
      obtain ⟨wire, frame, rfl⟩ := (Inline.readFrame_iff ..).mp read
      rw [head_append (inline_nonempty frame)] at first
      exact ⟨wire, by simpa [Wire.FrameAt, first] using frame, rfl⟩
  · rintro ⟨wire, frame, rfl⟩
    unfold Wire.FrameAt at frame
    split at frame
    · rename_i first
      rw [head_append (by intro h; simp [h] at first) rest, ite_eq_left first]
      exact (Resp.readFrameAt_iff ..).mpr ⟨wire, frame, rfl⟩
    · rename_i first
      rw [head_append (inline_nonempty frame), ite_eq_right first]
      exact (Inline.readFrame_iff ..).mpr ⟨wire, frame, rfl⟩

theorem readFrame_progress {bytes : Bytes} {argv : List Bytes} {rest : Bytes}
    (h : Wire.readFrame bytes = .ok (argv, rest)) : rest.length < bytes.length := by
  obtain ⟨wire, frame, rfl⟩ := (readFrameAt_iff ..).mp h
  have nonempty : wire ≠ [] := by
    unfold Wire.FrameAt at frame
    split at frame
    · rename_i head
      intro empty
      simp [empty] at head
    · exact inline_nonempty frame
  simpa using List.length_pos_iff.mpr nonempty

end Silmaril.Proofs.Servers.Redis.Wire
