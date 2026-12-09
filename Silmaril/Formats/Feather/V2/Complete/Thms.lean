module

public import Silmaril.Formats.Feather.V2.Defs
public import Silmaril.Formats.Arrow.FileReader.Defs
import Silmaril.Proofs.Formats.Feather.V2.Complete
import Silmaril.Proofs.Formats.Feather.V2.Unique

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

/-- The uncompressed relation is functional: for fixed `limits`, the input
bytes determine the table. Both `WholeWire` witnesses are arbitrary. There is
no budget hypothesis, because the proof uses only the reader stages before the
aggregate budget check (`readIndex`, the block reads, `decodeBatch`), which
every witness fixes. The witnesses themselves are not claimed equal: for
example, a record's `body` may be any well-formed rope with the right bytes. -/
theorem Rel.unique {limits : ObservationLimits} {input : KBytes} {table table' : AbstractTable}
    (rel : Rel limits input table) (rel' : Rel limits input table') : table = table' :=
  Proofs.Formats.Feather.V2.Unique.rel_unique rel rel'

/-- The flattened view is functional too. -/
theorem flattenRel_unique {limits : ObservationLimits} {input : KBytes}
    {table table' : FlatTable} (rel : flattenRel limits input table)
    (rel' : flattenRel limits input table') : table = table' := by
  obtain ⟨batch, hRel, rfl⟩ := rel
  obtain ⟨batch', hRel', rfl⟩ := rel'
  rw [Rel.unique hRel hRel']

end Silmaril.Formats.Feather.V2
