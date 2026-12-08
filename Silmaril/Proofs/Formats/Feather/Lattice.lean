module

public import Silmaril.Formats.Feather.Lattice.Defs
import Silmaril.Formats.Feather.V2.Mixed.Thms
import Silmaril.Proofs.Formats.Feather.V1.PlainOfInt32
import Silmaril.Proofs.Formats.Feather.V1.CategoryOfPlain
import Silmaril.Formats.Arrow.FileReader.Thms
import Silmaril.Prelude.Bytes.Thms
import Init.Omega

public section

namespace Silmaril.Proofs.Formats.Feather.Lattice

open Silmaril Silmaril.Formats.Arrow Silmaril.Formats.Arrow.FileReader
open Silmaril.Formats.Feather Silmaril.Formats.Feather.Lattice

theorem take_of_read {input : KBytes} (source : input.wf = true) {width value : Nat}
    (inside : width ≤ input.len) (read : input.read 0 width = value) :
    input.toList.take width = KBytes.unpack width value := by
  have := KBytes.unpack_read input source (off := 0) (w := width) (by omega)
  rw [read] at this
  simpa using this.symm

theorem framing_magic {input : KBytes} (framing : V1.LegacyFraming input) : V1Magic input := by
  have := take_of_read framing.inputWf (by have := framing.minimumSize; omega) framing.header
  unfold V1Magic
  rw [this]
  decide

theorem readFooterSpan_magic {limits : Silmaril.Formats.Arrow.Limits} {input : KBytes}
    {span : FooterSpan input}
    (read : readFooterSpan limits input = .ok span) :
    input.wf = true ∧ 18 ≤ input.len ∧ input.read 0 6 = magic := by
  unfold readFooterSpan at read
  split at read
  · contradiction
  rename_i source
  split at read
  · contradiction
  rename_i long
  split at read
  · contradiction
  rename_i magics
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Decidable.not_not] at magics
  exact ⟨Decidable.not_not.mp source, by omega, magics.1⟩

theorem footerSpan_magic {limits : Silmaril.Formats.Arrow.Limits} {input : KBytes}
    {span : FooterSpan input}
    (read : readFooterSpan limits input = .ok span) : V2Magic input := by
  obtain ⟨source, long, header⟩ := readFooterSpan_magic read
  have := take_of_read source (by omega) header
  unfold V2Magic
  rw [this]
  decide

theorem v1_magic {input : KBytes} {table : Table} (point : V1Point input table) :
    V1Magic input := by
  obtain ⟨framing, _⟩ := point
  exact framing_magic framing

theorem v2_magic {limits : V2.Mixed.Limits} {input : KBytes} {table : Table}
    (point : V2Point limits input table) : V2Magic input := by
  obtain ⟨_, ⟨_, ⟨wire⟩, _⟩, _⟩ := point
  exact footerSpan_magic wire.footerSpan

theorem magic_disjoint {input : KBytes} (v1 : V1Magic input) (v2 : V2Magic input) : False := by
  unfold V1Magic at v1
  unfold V2Magic at v2
  have : (input.toList.take 6).take 4 = input.toList.take 4 := by
    simp [List.take_take]
  rw [v2, v1] at this
  exact absurd this (by decide)

theorem points_disjoint {limits : V2.Mixed.Limits} {input : KBytes} {left right : Table}
    (v1 : V1Point input left) (v2 : V2Point limits input right) : False :=
  magic_disjoint (v1_magic v1) (v2_magic v2)

theorem either_v1_iff {limits : V2.Mixed.Limits} {input : KBytes} {table : Table} :
    EitherPoint limits input table ∧ V1Magic input ↔ V1Point input table := by
  constructor
  · rintro ⟨point | point, magic⟩
    · exact point
    · exact (magic_disjoint magic (v2_magic point)).elim
  · intro point
    exact ⟨.inl point, v1_magic point⟩

theorem either_v2_iff {limits : V2.Mixed.Limits} {input : KBytes} {table : Table} :
    EitherPoint limits input table ∧ V2Magic input ↔ V2Point limits input table := by
  constructor
  · rintro ⟨point | point, magic⟩
    · exact (magic_disjoint (v1_magic point) magic).elim
    · exact point
  · intro point
    exact ⟨.inr point, v2_magic point⟩

theorem homogeneous_le {limits : V2.Mixed.Limits} {input : KBytes} {table : Table}
    (point : V2HomogeneousPoint limits input table) : V2Point limits input table := by
  obtain ⟨batches, join, flat⟩ := point
  exact ⟨batches, V2.Mixed.join_le join, flat⟩

theorem int32_le_plain {input : KBytes} {table : Table} (point : V1Int32Point input table) :
    V1PlainPoint input table := by
  obtain ⟨framing, metadata, columns, observation, wire, rfl⟩ := point
  exact ⟨framing, metadata, _, Proofs.Formats.Feather.V1.PlainOfInt32.wire_of_int32 wire⟩

theorem plain_le_v1 {input : KBytes} {table : Table} (point : V1PlainPoint input table) :
    V1Point input table := by
  obtain ⟨framing, metadata, columns, wire⟩ := point
  exact ⟨framing, metadata, _, columns,
    Proofs.Formats.Feather.V1.CategoryOfPlain.wire_of_plain wire⟩

theorem int32_le_v1 {input : KBytes} {table : Table} (point : V1Int32Point input table) :
    V1Point input table :=
  plain_le_v1 (int32_le_plain point)

end Silmaril.Proofs.Formats.Feather.Lattice
