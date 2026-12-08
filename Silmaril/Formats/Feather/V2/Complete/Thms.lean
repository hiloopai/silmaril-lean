module

public import Silmaril.Formats.Feather.V2.Defs
public import Silmaril.Formats.Arrow.FileReader.Defs
import Silmaril.Proofs.Formats.Feather.V2.Complete

public section

/-! # Completeness of the uncompressed Feather V2 reader

Every file in the uncompressed relation `V2.Rel limits input table` is read by
`FileReader.readRows limits input`, with exactly `table.fields` and
`table.batches`. One extra condition is needed: `readRows` checks an
aggregate row and cell budget over the whole file
(`Body.checkBudget limits fields rows`), and `Rel` deliberately keeps only the
per-batch budget. That is the only extra hypothesis. `Rel` is unchanged and
does not mention the reader.

The proof uses the outer witnesses in `WholeWire`. The footer span, footer,
Schema envelope and message, `BlocksFit` and EOS make `readIndex` succeed.
For each record, the envelope, the `readMessage` result and the exact body
bytes make `Index.readBlock` succeed. `decodeBatch_iff` then turns the
witness's `BatchWire` into a successful decode. The witness may hold its body
in any well-formed rope with the same bytes as the reader's slice; the proof
transfers the column observations between the two. -/

namespace Silmaril.Formats.Feather.V2

open Silmaril Silmaril.Formats.Arrow

theorem readRows_complete {limits : ObservationLimits} {input : KBytes} {table : AbstractTable}
    (rel : Rel limits input table)
    (budget : Body.checkBudget limits table.fields.length table.rowCount = .ok ()) :
    FileReader.readRows limits input = .ok ⟨table.fields, table.batches⟩ :=
  Proofs.Formats.Feather.V2.Complete.readRows_complete rel budget

end Silmaril.Formats.Feather.V2
