module

public import Silmaril.Formats.Feather.Lattice.Defs
import Silmaril.Proofs.Formats.Feather.Lattice

public section

/-! Laws of the Feather version lattice. Every magic fact is derived from the
wire judgments: `V1.LegacyFraming.header` for V1 and the V2 footer-span check
for V2. -/

namespace Silmaril.Formats.Feather.Lattice

open Silmaril

theorem v1_magic {input : KBytes} {table : Table} (point : V1Point input table) :
    V1Magic input :=
  Proofs.Formats.Feather.Lattice.v1_magic point

theorem v2_magic {limits : V2.Mixed.Limits} {input : KBytes} {table : Table}
    (point : V2Point limits input table) : V2Magic input :=
  Proofs.Formats.Feather.Lattice.v2_magic point

/-- No byte string carries both leading magics. -/
theorem magic_disjoint {input : KBytes} (v1 : V1Magic input) (v2 : V2Magic input) : False :=
  Proofs.Formats.Feather.Lattice.magic_disjoint v1 v2

/-- No byte string is in both version points, whatever the two tables. -/
theorem points_disjoint {limits : V2.Mixed.Limits} {input : KBytes} {left right : Table}
    (v1 : V1Point input left) (v2 : V2Point limits input right) : False :=
  Proofs.Formats.Feather.Lattice.points_disjoint v1 v2

/-- Restricting the union to the V1 magic gives the V1 point. -/
theorem either_v1_iff {limits : V2.Mixed.Limits} {input : KBytes} {table : Table} :
    EitherPoint limits input table ∧ V1Magic input ↔ V1Point input table :=
  Proofs.Formats.Feather.Lattice.either_v1_iff

/-- Restricting the union to the V2 magic gives the V2 point. -/
theorem either_v2_iff {limits : V2.Mixed.Limits} {input : KBytes} {table : Table} :
    EitherPoint limits input table ∧ V2Magic input ↔ V2Point limits input table :=
  Proofs.Formats.Feather.Lattice.either_v2_iff

/-- Every V1 INT32 witness is a V1 nullable PLAIN witness for the same
metadata and the adapted table. -/
theorem int32_le_plain {input : KBytes} {table : Table} (point : V1Int32Point input table) :
    V1PlainPoint input table :=
  Proofs.Formats.Feather.Lattice.int32_le_plain point

/-- Every V1 nullable PLAIN witness is a CATEGORY witness with every column of
kind `plain`. -/
theorem plain_le_v1 {input : KBytes} {table : Table} (point : V1PlainPoint input table) :
    V1Point input table :=
  Proofs.Formats.Feather.Lattice.plain_le_v1 point

theorem int32_le_v1 {input : KBytes} {table : Table} (point : V1Int32Point input table) :
    V1Point input table :=
  Proofs.Formats.Feather.Lattice.int32_le_v1 point

/-- The union of the homogeneous V2 codec points is inside the per-record V2
point. -/
theorem homogeneous_le {limits : V2.Mixed.Limits} {input : KBytes} {table : Table}
    (point : V2HomogeneousPoint limits input table) : V2Point limits input table :=
  Proofs.Formats.Feather.Lattice.homogeneous_le point

end Silmaril.Formats.Feather.Lattice
