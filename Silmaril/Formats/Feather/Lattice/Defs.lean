module

public import Silmaril.Formats.Feather.V1.Int32.Defs
public import Silmaril.Formats.Feather.V1.Plain.Defs
public import Silmaril.Formats.Feather.V1.Category.Defs
public import Silmaril.Formats.Feather.V2.Mixed.Defs

/-! # Feather version lattice over one ordered table carrier

The Feather V1 and V2 points relate bytes to the same ordered logical table:
`V2.FlatTable` (Arrow fields, then rows of nullable cells in file order). It is
the existing default row view of the V2 relation. No separate carrier is
introduced.

Current profiles. These are not full Feather coverage:

* `V1Point`: the V1 CATEGORY profile (`V1.Category.Wire`). Its columns are
  nullable PLAIN `int32`/`utf8` columns, or CATEGORY columns with `int32`
  indices and `utf8` levels, projected to `utf8` values;
* `V1PlainPoint`: the V1 nullable PLAIN profile (`V1.Plain.Wire`). Every PLAIN
  witness is a CATEGORY witness in which every column has kind `plain`
  (`plain_le_v1`);
* `V1Int32Point`: the narrower V1 null-free INT32 profile (`V1.Int32.Wire`),
  carried to the table by `v1Table`. That adapter gives each column an Arrow
  `int32` field with `nullable := true`, matching how Arrow readers expose V1
  columns, and makes each signed value a present `int32` cell. `Lattice/Thms.lean`
  proves `V1Int32Point ≤ V1Point` for every witness;
* `V2Point`: the V2 per-record codec policy (`V2.Mixed.WholeWire`), with record
  cuts forgotten. It contains the uncompressed, LZ4_FRAME and ZSTD points.
  Any record may use any of these codecs;
* `V2HomogeneousPoint`: the union of the three single-codec V2 points, with
  record cuts forgotten. It is contained in `V2Point`, and the mixed fixture
  shows the containment is strict;
* `EitherPoint`: `V1Point ∨ V2Point`.

`V1Magic` and `V2Magic` are statements about the source bytes: the V1 `FEA1`
and the V2 `ARROW1` leading magic. `Lattice/Thms.lean` derives each from the
existing wire judgments; they are not assumed. -/

@[expose] public section

namespace Silmaril.Formats.Feather.Lattice

open Silmaril Silmaril.Formats.Arrow

abbrev Table := V2.FlatTable

/-- The V1 INT32 observation as an ordered table. -/
def v1Table (observation : V1.Int32.Observation) : Table where
  fields := observation.fields.map fun name => ⟨name, true, .int32⟩
  rows := observation.rows.map fun row => row.map fun value => some (.int32 (Int32.ofInt value))

def V1Int32Point (input : KBytes) (table : Table) : Prop :=
  ∃ (framing : V1.LegacyFraming input) (metadata : V1.Table) (columns : List (List Int))
    (observation : V1.Int32.Observation),
    V1.Int32.Wire framing metadata columns observation ∧ v1Table observation = table

def V1PlainPoint (input : KBytes) (table : Table) : Prop :=
  ∃ (framing : V1.LegacyFraming input) (metadata : V1.Table)
    (columns : List (List (Option Value))), V1.Plain.Wire framing metadata columns table

def V1Point (input : KBytes) (table : Table) : Prop :=
  ∃ (framing : V1.LegacyFraming input) (metadata : V1.Table) (kinds : List V1.Category.Kind)
    (columns : List (List (Option Value))), V1.Category.Wire framing metadata kinds columns table

def V2Point (limits : V2.Mixed.Limits) (input : KBytes) (table : Table) : Prop :=
  ∃ batches : V2.AbstractTable, V2.Mixed.Rel limits input batches ∧ batches.flatten = table

def V2HomogeneousPoint (limits : V2.Mixed.Limits) (input : KBytes) (table : Table) : Prop :=
  ∃ batches : V2.AbstractTable,
    V2.Mixed.HomogeneousJoin limits input batches ∧ batches.flatten = table

def EitherPoint (limits : V2.Mixed.Limits) (input : KBytes) (table : Table) : Prop :=
  V1Point input table ∨ V2Point limits input table

/-- The V1 leading magic `FEA1`. -/
def v1MagicBytes : List UInt8 := [0x46, 0x45, 0x41, 0x31]

/-- The Arrow IPC file leading magic `ARROW1`. -/
def v2MagicBytes : List UInt8 := [0x41, 0x52, 0x52, 0x4f, 0x57, 0x31]

def V1Magic (input : KBytes) : Prop := input.toList.take 4 = v1MagicBytes

def V2Magic (input : KBytes) : Prop := input.toList.take 6 = v2MagicBytes

end Silmaril.Formats.Feather.Lattice
