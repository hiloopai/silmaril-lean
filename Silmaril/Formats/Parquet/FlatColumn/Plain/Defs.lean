module

public import Silmaril.Formats.Parquet.FlatColumn.Defs

/-! A PLAIN data-page callback for the common column walk, for any scalar kind.

The page parameters, including the column's footer codec, come from the frame
header and chunk metadata. The existing `ScalarPage.decode` checks the exact
body, expands it under that codec and reconstructs the nullable slots. This
generalizes `Plain.ByteArray.File.decodePage` to every `ScalarPage.Kind`. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.FlatColumn.Plain

inductive PageError where
  | nonDataPage
  | scalar (reason : ScalarPage.Error)
  deriving DecidableEq, Repr

def decodePage (kind : ScalarPage.Kind) (limits : ScalarPage.Limits) (layout : FlatColumn.Layout) :
    FlatColumn.DecodePage kind.Value PageError :=
  fun _ metadata header body =>
    match FlatColumn.pageParameters layout metadata.codec header with
    | none => .error .nonDataPage
    | some params => (ScalarPage.decode kind params limits body).mapError .scalar

end Silmaril.Formats.Parquet.FlatColumn.Plain
