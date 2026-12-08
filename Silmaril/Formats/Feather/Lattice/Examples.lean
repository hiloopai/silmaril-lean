module

public import Silmaril.Formats.Feather.Lattice.Thms
public import Silmaril.Formats.Feather.V1.Int32.Examples
public import Silmaril.Formats.Feather.V2.Lz4.Fixture
public import Silmaril.Formats.Feather.V2.Mixed.Fixture
import Silmaril.Formats.Feather.V2.Lz4.Examples
import Silmaril.Formats.Feather.V2.Mixed.Examples
import Silmaril.Formats.Feather.V2.Mixed.Thms

public section

/-! Pinned fixtures in each lattice point (kernel theorems). These exercise the
current profiles only. -/

namespace Silmaril.Formats.Feather.Lattice.Examples

open Silmaril Silmaril.Formats.Feather

/-- The PyArrow V1 INT32 fixture enters the union through the V1 injection. -/
theorem v1_fixture :
    EitherPoint {} V1.Int32.Examples.fixture
      (v1Table { fields := ["a", "b"], rows := [[1, 3], [2, 4]] }) :=
  .inl ⟨_, _, _, _, V1.Int32.Examples.fixture_wire_explicit, rfl⟩

/-- The PyArrow V2 LZ4_FRAME fixture enters the union through the V2 injection. -/
theorem v2_lz4_fixture :
    EitherPoint {} V2.Lz4.Fixture.feather V2.Lz4.Fixture.expected.flatten :=
  .inr ⟨_, V2.Mixed.join_le (.inr (.inl V2.Lz4.Examples.feather_rel)), rfl⟩

/-- The mixed LZ4/uncompressed fixture is in the per-record V2 point but not in
the union of the homogeneous codec points, for any table. -/
theorem mixed_fixture :
    V2Point {} V2.Mixed.Fixture.mixed V2.Mixed.Fixture.expected.flatten ∧
      ∀ table, ¬ V2HomogeneousPoint {} V2.Mixed.Fixture.mixed table := by
  refine ⟨⟨_, V2.Mixed.Examples.mixed_rel, rfl⟩, ?_⟩
  rintro table ⟨batches, join, _⟩
  exact V2.Mixed.Examples.mixed_not_join batches join

end Silmaril.Formats.Feather.Lattice.Examples
