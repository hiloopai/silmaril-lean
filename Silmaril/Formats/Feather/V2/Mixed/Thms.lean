module

public import Silmaril.Formats.Feather.V2.Mixed.Defs
import Silmaril.Proofs.Formats.Feather.V2.MixedUnique
import Silmaril.Proofs.Formats.Feather.V2.Mixed

public section

namespace Silmaril.Formats.Feather.V2.Mixed

open Silmaril

/-- A successful check yields a mixed witness with the reported codecs. -/
theorem readFile_sound {limits : Limits} {input : KBytes} {table : AbstractTable}
    {codecs : List BodyCodec} (read : readFile limits input = .ok (table, codecs)) :
    Nonempty (WholeWire limits input table codecs) :=
  Proofs.Formats.Feather.V2.Mixed.readFile_sound read

theorem rel_of_readFile {limits : Limits} {input : KBytes} {table : AbstractTable}
    {codecs : List BodyCodec} (read : readFile limits input = .ok (table, codecs)) :
    Rel limits input table :=
  ⟨codecs, readFile_sound read, fun _ _ => rfl⟩

/-- Every homogeneous point is inside the per-record policy. -/
theorem join_le {limits : Limits} {input : KBytes} {table : AbstractTable}
    (join : HomogeneousJoin limits input table) : Rel limits input table :=
  Proofs.Formats.Feather.V2.Mixed.join_le join

/-- A mixed witness whose codecs are all `c` is a witness of the point `c`. -/
theorem plain_of_uniform {limits : Limits} {input : KBytes} {table : AbstractTable}
    {codecs : List BodyCodec} (wire : WholeWire limits input table codecs)
    (uniform : ∀ codec ∈ codecs, codec = .uncompressed) :
    V2.Rel limits.observation input table :=
  Proofs.Formats.Feather.V2.Mixed.plain_of_uniform wire uniform

theorem lz4_of_uniform {limits : Limits} {input : KBytes} {table : AbstractTable}
    {codecs : List BodyCodec} (wire : WholeWire limits input table codecs)
    (uniform : ∀ codec ∈ codecs, codec = .lz4Frame) :
    Lz4.Rel limits.lz4 input table :=
  Proofs.Formats.Feather.V2.Mixed.lz4_of_uniform wire uniform

theorem zstd_of_uniform {limits : Limits} {input : KBytes} {table : AbstractTable}
    {codecs : List BodyCodec} (wire : WholeWire limits input table codecs)
    (uniform : ∀ codec ∈ codecs, codec = .zstd) :
    Zstd.Rel limits.zstdBatch input table :=
  Proofs.Formats.Feather.V2.Mixed.zstd_of_uniform wire uniform

/-- Each record admits one body codec: the uncompressed, BUFFER/LZ4_FRAME and
BUFFER/ZSTD metadata readers are disjoint on the same record bytes
(`BodyCompression.plain_not_lz4`, `plain_not_zstd`, `lz4_not_zstd`). So for
fixed limits and input, the table and the per-record codecs are determined. -/
theorem WholeWire.unique {limits : Limits} {input : KBytes} {table table' : AbstractTable}
    {codecs codecs' : List BodyCodec} (wire : WholeWire limits input table codecs)
    (wire' : WholeWire limits input table' codecs') : table = table' ∧ codecs = codecs' :=
  Proofs.Formats.Feather.V2.MixedUnique.wholeWire_unique wire wire'

/-- The mixed-codec relation is functional under any codec policies. -/
theorem RelWith.unique {allowed allowed' : BodyCodec → Bool} {limits : Limits} {input : KBytes}
    {table table' : AbstractTable} (rel : RelWith allowed limits input table)
    (rel' : RelWith allowed' limits input table') : table = table' :=
  Proofs.Formats.Feather.V2.MixedUnique.relWith_unique rel rel'

theorem Rel.unique {limits : Limits} {input : KBytes} {table table' : AbstractTable}
    (rel : Rel limits input table) (rel' : Rel limits input table') : table = table' :=
  RelWith.unique rel rel'

/-- The flattened view of the mixed relation is functional too. -/
theorem flatten_unique {limits : Limits} {input : KBytes} {table table' : AbstractTable}
    (rel : Rel limits input table) (rel' : Rel limits input table') :
    table.flatten = table'.flatten := by
  rw [Rel.unique rel rel']

end Silmaril.Formats.Feather.V2.Mixed
