module

public import Silmaril.Formats.Parquet.DeltaBinaryPacked.Writer.Defs

public section

namespace Silmaril.Proofs.Formats.Parquet.DeltaBinaryPacked.Writer

open Silmaril.Formats (Bytes)
open Silmaril.Formats.Parquet.DeltaBinaryPacked
open Silmaril.Formats.Parquet.DeltaBinaryPacked.Writer

theorem encode_checked {limits : Limits} {values : List Int64} {wire : Bytes}
    (emitted : encode limits values = .ok wire) :
    ∃ measured, Internal.plan limits values = .ok measured ∧
      wire = measured.wire ∧ Internal.Checked limits values measured wire := by
  unfold encode at emitted
  cases planned : Internal.plan limits values with
  | error cause => simp [planned, Bind.bind, Except.bind] at emitted
  | ok measured =>
    by_cases checked : Internal.Checked limits values measured measured.wire
    · simp [planned, Bind.bind, Except.bind, checked, Pure.pure] at emitted
      cases emitted
      exact ⟨measured, rfl, rfl, checked⟩
    · simp [planned, Bind.bind, Except.bind, checked] at emitted

end Silmaril.Proofs.Formats.Parquet.DeltaBinaryPacked.Writer
