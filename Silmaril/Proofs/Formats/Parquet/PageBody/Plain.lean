module

public import Silmaril.Formats.Parquet.PageBody.Defs
public import Silmaril.Formats.Parquet.FlatColumn.Plain.Defs
import Silmaril.Formats.Parquet.ScalarPage.Thms
import Silmaril.Proofs.Formats.Parquet.PageBody.Bridge

public section

namespace Silmaril.Proofs.Formats.Parquet.PageBody

open Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.PageBody

theorem plain_decodePage_holds {kind : ScalarPage.Kind} {limits : ScalarPage.Limits}
    {layout : FlatColumn.Layout} {leaf : Footer.SchemaElement} {metadata : Footer.ColumnMetadata}
    {header : Page.Header} {body : Silmaril.Formats.Bytes} {slots : List (Option kind.Value)}
    (decoded : FlatColumn.Plain.decodePage kind limits layout leaf metadata header body = .ok slots)
    (specified : ∀ codec, Payload.Codec.ofId metadata.codec = some codec → Specified codec) :
    ∃ params expanded, FlatColumn.pageParameters layout metadata.codec header = some params ∧
      Holds metadata.codec params.sizes params.version body.toList expanded ∧
      Fits limits params.sizes := by
  unfold FlatColumn.Plain.decodePage at decoded
  cases found : FlatColumn.pageParameters layout metadata.codec header with
  | none => simp [found] at decoded
  | some params =>
    cases read : ScalarPage.decode kind params limits body with
    | error _ => simp [found, read, Except.mapError] at decoded
    | ok output =>
      obtain ⟨page, _, prepared, _⟩ := ScalarPage.decode_sound read
      obtain ⟨layout', valid, wire⟩ := ScalarPage.prepare_sound prepared
      have codec := pageParameters_codec found
      obtain ⟨expanded, holds⟩ := holds_of_prepared wire (codec ▸ specified)
      exact ⟨params, expanded, rfl, codec ▸ holds, validateFor_fits valid⟩

end Silmaril.Proofs.Formats.Parquet.PageBody
