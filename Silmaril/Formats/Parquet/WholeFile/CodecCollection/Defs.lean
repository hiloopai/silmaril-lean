module

public import Silmaril.Formats.Parquet.WholeFile.Defs
public import Silmaril.Formats.Parquet.PageBody.Collection.Defs

/-! # The two-leaf PLAIN whole-file profile over a codec collection

An additive statement about the existing profile `WholeFile.valid`, which is
unchanged. It does not define a new validity relation.

`ColumnPagesWith t snapshot ordinal framing group` says that column `ordinal`
of `group` has codec 0, and every frame of its framed chunk is a page body
satisfying `PageBody.HoldsWith t` under codec 0. The frames are those the
profile already enumerates (`Page.readChunk` over the column span).

**Why only codec 0, and why no new relation.** The profile is codec-0 only:
its column wires are `FlatColumn.ColumnWire`, which is
`ColumnWireFor .uncompressed` and requires `column.metadata.codec = 0`. Its page
premises are reader-callback successes (`FlatColumn.CallbackWire` for the INT32
and BYTE_ARRAY page readers). Each callback expands the body and decodes the
PLAIN values and levels in one step, and no declarative value-from-expanded-bytes
relation exists to pair with `HoldsWith`. The whole-file `Derivation` is itself
stated by reader success. Threading `t` into the relation would need a
declarative page relation in `FlatColumn`, shared with other profiles, or a copy
of the model. So `t` enters through this refinement instead:
`Thms.valid_pagesWith` shows that every `valid` file's pages satisfy
`HoldsWith t`, for every `t` whose codec-0 relation contains the identity,
including the default `PageBody.table`. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.WholeFile

open Silmaril.Formats.Compression

/-- Column `ordinal` of `group` has codec 0, and every frame of its chunk is a
codec-0 page body under `t`. -/
def ColumnPagesWith (t : Lossless.Table Lossless.Bytes Int) (snapshot : Snapshot.Checked) (ordinal : Nat)
    (framing : Page.Limits) (group : Footer.RowGroup) : Prop :=
  ∃ column chunk frames,
    group.columns[ordinal]? = some column ∧ column.metadata.codec = 0 ∧
    Page.columnSpan snapshot.footer.start column.metadata = some chunk ∧
    Page.readChunk framing snapshot.bytes chunk = .ok frames ∧
    ∀ frame ∈ frames, ∃ sizes version expanded,
      PageBody.HoldsWith t 0 sizes version (FlatColumn.frameBody snapshot.bytes frame).toList expanded

end Silmaril.Formats.Parquet.WholeFile
