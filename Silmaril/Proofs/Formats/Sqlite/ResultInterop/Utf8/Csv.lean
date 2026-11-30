module

public import Silmaril.Formats.Sqlite.ResultInterop.Utf8.Csv.Defs
import Silmaril.Formats.Sqlite.ResultInterop.Utf8.Thms
import Silmaril.Formats.Csv.Typed.Utf8.Bounded.Thms
import Silmaril.Formats.Csv.Typed.Utf8.Thms
import Silmaril.Formats.Csv.Typed.Codecs.Thms
import Batteries.Data.List.Lemmas
import Mathlib.Data.List.Forall2

public section

namespace Silmaril.Proofs.Formats.Sqlite.ResultInterop.Utf8.Csv

open Silmaril.SQLite.Relational
open Silmaril.Formats.Csv.Utf8 (Dialect)
open Silmaril.Formats.Csv hiding encode decode
open Silmaril.Formats.Sqlite.ResultInterop.Utf8
open Silmaril.Formats.Sqlite.ResultInterop.Utf8.Csv

private theorem codecs_parsePrint (column : Column) : (codecs column).ParsePrint := by
  intro value bytes printed
  rcases value with (v | _ | _)
  · cases column <;> cases v <;> simp [codecs] at printed ⊢
    · exact Typed.Codecs.int32_parsePrint printed
    · exact Typed.Utf8.string_parsePrint printed
  · cases column <;> simp [codecs] at printed
  · cases column <;> simp [codecs] at printed

theorem decode_encode {limits : Limits} {descriptor : Descriptor} {source : List (List SqlValue)}
    {wire : Silmaril.Formats.Csv.Bytes} {dialect : Dialect}
    (written : encode limits descriptor source dialect = .ok wire) :
    ∃ table : Table descriptor,
      toTable descriptor source = .ok table ∧
      decode limits descriptor wire dialect = .ok ⟨table, source⟩ := by
  unfold encode at written
  split at written
  · simp at written
  rename_i rowCap
  cases converted : toTable descriptor source with
  | error cause => simp [converted, Except.mapError, Bind.bind, Except.bind] at written
  | ok table =>
    cases encoded : Typed.Utf8.encode (csvSchema descriptor) codecs table dialect with
    | error cause => simp [converted, encoded, Except.mapError, Bind.bind, Except.bind] at written
    | ok output =>
      simp only [converted, encoded, Except.mapError, Bind.bind, Except.bind] at written
      split at written
      · simp at written
      rename_i byteCap
      have same : output = wire := Except.ok.inj written
      subst wire
      have read := Typed.Utf8.decode_encode codecs_parsePrint encoded
      have restored := (toTable_ok_iff descriptor source table).mp converted
      have within : table.length ≤ limits.maxRows := by
        have count : table.length = source.length := by
          unfold toTable at converted
          simpa using (List.mapM_eq_ok_iff_forall₂.mp converted).length_eq.symm
        omega
      have bounded := (Typed.Utf8.Bounded.decode_ok_iff (csvSchema descriptor) codecs
        limits.maxRows output table dialect).mpr ⟨read, within⟩
      exact ⟨table, rfl, by simp [decode, byteCap, bounded, restored, Except.mapError,
        Bind.bind, Except.bind, Except.map]⟩

end Silmaril.Proofs.Formats.Sqlite.ResultInterop.Utf8.Csv
