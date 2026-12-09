# Lawful table-encoding bridge for Parquet

`Silmaril.Semantics.Relational.LosslessBridge` connects the two byte carriers
used by the relational and compression layers.

- `FormatRelation Table` relates `Silmaril.Formats.Bytes` to a table.
- `Lossless.Rel Table` relates `List UInt8` to the same table.
- `FormatRelation.toLossless` and `FormatRelation.ofLossless` use the existing
  `Bytes.ofList` and `Bytes.toList` conversions.
- `FormatRelation.toLosslessEquiv` is an equivalence between lawful structured-
  byte relations and `Lossless Table`.

Lawfulness is required at the bridge. The equivalence does not turn an
arbitrary serializer or an ambiguous relation into a lossless code.

`Silmaril.Formats.Parquet.WholeFile.Ordered.Lossless` provides a scoped
concrete adapter. `canonicalRelation` fixes the existing ordered reader and
its default limits, so a successful result is an equality
`readFile {} bytes = .ok table`. `canonicalRelation_lawful` follows from
function equality, and `canonicalRelation_sound` lifts each success through
`Ordered.readFile_valid` into the existing source-bound ordered relation.
`canonicalLossless` packages the same relation over list octets.

This adapter is an executable-reader profile. It does not replace the
independent Parquet bytes-to-AST relation, does not erase footer, page,
row-group or codec witnesses, and does not claim uniqueness for arbitrary
reader limits or arbitrary framing witnesses. The AST composition can consume
it as a lawful table view once its source-bound wire derivation is available.

## Feather V1 handoff

`Silmaril.Formats.Feather.Lattice.Lossless` provides the matching KBytes-side
adapter. `toLosslessPoint` packages an existing `KBytes → table → Prop` point
only after a whole-byte lawfulness proof is supplied. `v1Point_witness` keeps
the framing, metadata, CATEGORY kinds, physical cells and logical table in the
underlying `V1.Category.Wire` witness. The adapter does not infer structural
KBytes equality from equal octets.

The Feather V1 congruence slice now exports `LegacyFraming.congr_of_equiv`,
`Metadata.readTableMetadata_content`, `Metadata.MetadataAt.unique_content`,
and the matching CATEGORY metadata theorems. They transport framing and
metadata/table witnesses across well-formed KBytes trees with equal content.
The remaining independent-wire lemma is `Physical.Wire.congr_of_equiv`, which
must transport the header-padding check, every `ColumnsWire` cell/layout
judgment, and the `physical` observation across those trees. `Physical.Wire.unique_input`
only handles two framings of the same KBytes term, so no unconditional
cross-KBytes lawfulness claim is made for the full physical bundle here.
