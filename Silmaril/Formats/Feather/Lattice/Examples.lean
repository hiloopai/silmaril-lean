module

public import Silmaril.Formats.Feather.Lattice.Thms
public import Silmaril.Formats.Feather.V1.Int32.Examples
public import Silmaril.Formats.Feather.V1.Plain.Examples
public import Silmaril.Formats.Feather.V1.Category.Examples
public import Silmaril.Formats.Feather.V1.Category.ExplicitNoneExamples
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

/-- The PyArrow V1 INT32 fixture is in the INT32 subprofile, and so enters the
union through the V1 injection. -/
theorem v1_int32_fixture :
    V1Int32Point V1.Int32.Examples.fixture
      (v1Table { fields := ["a", "b"], rows := [[1, 3], [2, 4]] }) :=
  ⟨_, _, _, _, V1.Int32.Examples.fixture_wire_explicit, rfl⟩

theorem v1_fixture :
    EitherPoint {} V1.Int32.Examples.fixture
      (v1Table { fields := ["a", "b"], rows := [[1, 3], [2, 4]] }) :=
  .inl (int32_le_v1 v1_int32_fixture)

/-- The PyArrow V1 nullable fixture is in the PLAIN subprofile, and so enters
the union through the V1 injection. -/
theorem v1_nullable_plain :
    V1PlainPoint V1.Plain.Examples.fixture V1.Plain.Examples.expected := by
  obtain ⟨table, columns, wire⟩ := V1.Plain.Examples.fixture_wire
  exact ⟨_, table, columns, wire⟩

theorem v1_nullable_fixture :
    EitherPoint {} V1.Plain.Examples.fixture V1.Plain.Examples.expected :=
  .inl (plain_le_v1 v1_nullable_plain)

/-- The PyArrow V1 CATEGORY fixture enters the union through the V1 injection,
with its projected `utf8` table. -/
theorem v1_category_fixture :
    EitherPoint {} V1.Category.Examples.fixture V1.Category.Examples.expected := by
  obtain ⟨table, columns, wire⟩ := V1.Category.Examples.fixture_wire
  exact .inl ⟨_, table, _, columns, wire⟩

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

/-- The V1 nullable fixture and the V2 LZ4 fixture are related to the same
ordered table. This is a fact about these two files only. -/
theorem v1_v2_same_table :
    V1.Plain.Examples.expected = V2.Lz4.Fixture.expected.flatten ∧
      EitherPoint {} V1.Plain.Examples.fixture V2.Lz4.Fixture.expected.flatten ∧
      EitherPoint {} V2.Lz4.Fixture.feather V2.Lz4.Fixture.expected.flatten := by
  have same : V1.Plain.Examples.expected = V2.Lz4.Fixture.expected.flatten := by decide
  exact ⟨same, same ▸ v1_nullable_fixture, v2_lz4_fixture⟩

/-- The explicit-`NONE` fixture enters the union through the V1 injection. -/
theorem v1_explicit_none_fixture :
    EitherPoint {} V1.Category.ExplicitNoneExamples.fixture
      V1.Category.ExplicitNoneExamples.expected := by
  obtain ⟨table, columns, wire⟩ := V1.Category.ExplicitNoneExamples.fixture_wire
  exact .inl ⟨_, table, _, columns, wire⟩

end Silmaril.Formats.Feather.Lattice.Examples
