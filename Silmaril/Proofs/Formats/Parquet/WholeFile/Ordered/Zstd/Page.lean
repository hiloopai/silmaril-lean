module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.Zstd.Defs
import Silmaril.Formats.Parquet.FlatColumn.Zstd.Thms

public section

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.Zstd

open Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.WholeFile
open Silmaril.Formats.Parquet.WholeFile.Ordered.Zstd

theorem decodeByteArrayZstd_sound {limits : Ordered.Zstd.Limits} {layout : FlatColumn.Layout}
    {leaf : Footer.SchemaElement} {metadata : Footer.ColumnMetadata} {header : Page.Header}
    {body : Silmaril.Formats.Bytes} {slots : List (Option Silmaril.Formats.Bytes)}
    (read : decodeByteArrayZstd limits layout leaf metadata header body = .ok slots) :
    ∃ params levels page values,
      FlatColumn.pageParameters layout metadata.codec header = some params ∧ params.codec = 6 ∧
      ScalarPage.validateFor 0 params limits.zstd.scalar body = .ok levels ∧
      body.length = params.sizes.compressed ∧
      FlatColumn.Zstd.PreparedWire limits.zstd params levels body page ∧
      Plain.ByteArray.decode limits.values (page.mask.count true) page.scalars = .ok values ∧
      FlatPage.reconstruct page.mask values = .ok slots := by
  unfold decodeByteArrayZstd at read
  cases params : FlatColumn.pageParameters layout metadata.codec header with
  | none => simp [params, throw, throwThe, MonadExceptOf.throw] at read
  | some p =>
    cases prepared : FlatColumn.Zstd.prepareFor 0 limits.zstd p body with
    | error _ => simp [params, prepared, bind, Except.bind] at read
    | ok page =>
      cases decoded : Plain.ByteArray.decode limits.values (page.mask.count true) page.scalars with
      | error _ => simp [params, prepared, decoded, bind, Except.bind, Except.mapError] at read
      | ok values =>
        cases rebuilt : FlatPage.reconstruct page.mask values with
        | error _ => simp [params, prepared, decoded, rebuilt, bind, Except.bind, Except.mapError] at read
        | ok out =>
          simp only [params, prepared, decoded, rebuilt, bind, Except.bind, Except.mapError,
            Except.ok.injEq] at read
          subst read
          obtain ⟨codec, levels, validated, length, _, _, wire⟩ := FlatColumn.Zstd.prepareFor_sound prepared
          exact ⟨p, levels, page, values, rfl, codec, validated, length, wire, decoded, rebuilt⟩

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.Zstd
