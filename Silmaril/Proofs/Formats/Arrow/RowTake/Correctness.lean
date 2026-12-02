module

public import Silmaril.Formats.Arrow.RowTake.Defs
import all Silmaril.Formats.Arrow.RowTake.Defs
import Silmaril.Formats.Arrow.Writer.Rows.Thms
import Silmaril.Formats.Arrow.StreamWriter.Thms

public section

namespace Silmaril.Proofs.Formats.Arrow.RowTake

open Silmaril.Formats Silmaril.Formats.Arrow

theorem select_eq_list {α : Type _} (rows : List α) (ordinals : Array Nat) :
    Arrow.RowTake.select rows ordinals = (ordinals.toList.mapM fun ordinal =>
      (rows[ordinal]?).elim (.error (.rowOutOfRange ordinal rows.length)) Except.ok) := by
  simp only [Arrow.RowTake.select, List.getElem?_toArray, List.size_toArray]

theorem getElem?_flatten_batch {α : Type _} (before : List (List α)) (batch : List α)
    (after : List (List α)) (localIndex : Nat) (within : localIndex < batch.length) :
    (before ++ batch :: after).flatten[before.flatten.length + localIndex]? = batch[localIndex]? := by
  simp [List.flatten_append, List.getElem?_append, within]

theorem take_readback {limits : Arrow.RowTake.Limits} {ordinals : Array Nat} {input wire : KBytes}
    (written : Arrow.RowTake.take limits ordinals input = .ok wire) :
    ∃ source rows,
      readRows limits.input input = .ok source ∧
      Arrow.RowTake.select source.batches.flatten ordinals = .ok rows ∧
      readRows limits.output wire = .ok ⟨source.fields, [rows]⟩ := by
  by_cases indexCap : ordinals.size > limits.indices
  · simp [Arrow.RowTake.take, indexCap] at written
  by_cases byteCap : input.len > limits.inputBytes
  · simp [Arrow.RowTake.take, indexCap, byteCap] at written
  simp only [Arrow.RowTake.take, ite_eq_right indexCap, ite_eq_right byteCap] at written
  cases decoded : readRows limits.input input with
  | error cause => simp [decoded, Except.mapError, Bind.bind, Except.bind] at written
  | ok source =>
    simp only [decoded, Except.mapError, Bind.bind, Except.bind] at written
    cases outputCheck : Arrow.RowTake.checkOutput limits.output source.fields.length ordinals.size with
    | error cause => simp [outputCheck] at written
    | ok _ =>
      simp only [outputCheck] at written
      cases chosen : Arrow.RowTake.select source.batches.flatten ordinals with
      | error cause => simp [chosen] at written
      | ok rows =>
        simp only [chosen] at written
        cases packed : Writer.packRows source.fields rows with
        | error cause => simp [packed] at written
        | ok batch =>
          simp only [packed] at written
          cases emitted : StreamWriter.emit limits.output source.fields [batch] with
          | error cause => simp [emitted] at written
          | ok bytes =>
            simp only [emitted, Except.ok.injEq] at written
            subst bytes
            have shape := (Writer.packRows_exact packed).2
            exact ⟨source, rows, rfl, chosen, by
              simpa [shape] using StreamWriter.emit_readRows emitted⟩

end Silmaril.Proofs.Formats.Arrow.RowTake
