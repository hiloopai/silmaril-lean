module

public import Silmaril.Formats.Feather.V2.Wide.Defs
public import Silmaril.Formats.Feather.V2.Mixed.Thms
public import Silmaril.Formats.Feather.V2.Mixed.Collection.Checked.Thms
public import Silmaril.Formats.Feather.V2.Mixed.Collection.Complete.Thms
import Silmaril.Proofs.Formats.Feather.V2.Wide

/-! # The widened Feather V2 carrier

`widen` embeds the existing carrier exactly, and `narrow?` inverts it on its
image. Relations and the codec-parametric reader transport along it with
their uniqueness, soundness and completeness. No `int64` cell is produced
yet: every table read or related here narrows. -/

public section

namespace Silmaril.Formats.Feather.V2.Wide

open Silmaril Silmaril.Formats.Arrow

theorem narrow?_widen (table : AbstractTable) : narrow? (widen table) = some table :=
  Proofs.Formats.Feather.V2.Wide.narrow?_widen table

theorem widen_of_narrow? {wide : Table} {table : AbstractTable}
    (narrow : narrow? wide = some table) : widen table = wide :=
  Proofs.Formats.Feather.V2.Wide.widen_of_narrow? narrow

theorem widen_injective {table table' : AbstractTable} (same : widen table = widen table') :
    table = table' :=
  Proofs.Formats.Feather.V2.Wide.widen_injective same

theorem flatten_widen (table : AbstractTable) :
    (widen table).flatten = widenFlat table.flatten :=
  Proofs.Formats.Feather.V2.Wide.flatten_widen table

/-- A transported relation holds exactly on widened tables that narrow to a
related one. -/
theorem Rel.iff {rel : KBytes → AbstractTable → Prop} {input : KBytes} {wide : Table} :
    Rel rel input wide ↔ ∃ table, narrow? wide = some table ∧ rel input table :=
  Proofs.Formats.Feather.V2.Wide.rel_iff

/-- Transport preserves functionality. -/
theorem Rel.unique {rel : KBytes → AbstractTable → Prop} {input : KBytes}
    (unique : ∀ {table table'}, rel input table → rel input table' → table = table')
    {wide wide' : Table} (holds : Rel rel input wide) (holds' : Rel rel input wide') :
    wide = wide' := by
  obtain ⟨table, h, rfl⟩ := holds; obtain ⟨table', h', rfl⟩ := holds'; rw [unique h h']

/-- The mixed-codec relation, transported, is functional. -/
theorem mixed_unique {limits : Mixed.Limits} {input : KBytes} {wide wide' : Table}
    (holds : Rel (Mixed.Rel limits) input wide) (holds' : Rel (Mixed.Rel limits) input wide') :
    wide = wide' :=
  Rel.unique Mixed.Rel.unique holds holds'

/-- The widened reader succeeds exactly when the existing one does, with the
widened table and the same slots. -/
theorem readFileWith_eq {collection : List Mixed.CheckedRecordCodec}
    {observation : ObservationLimits} {input : KBytes} {wide : Table}
    {slots : List (Option Nat)} :
    readFileWith collection observation input = .ok (wide, slots) ↔
      ∃ table, Mixed.readFileWith collection observation input = .ok (table, slots) ∧
        widen table = wide :=
  Proofs.Formats.Feather.V2.Wide.readFileWith_eq

/-- Every table the widened reader returns narrows. -/
theorem readFileWith_narrow {collection : List Mixed.CheckedRecordCodec}
    {observation : ObservationLimits} {input : KBytes} {wide : Table}
    {slots : List (Option Nat)}
    (read : readFileWith collection observation input = .ok (wide, slots)) :
    ∃ table, narrow? wide = some table := by
  obtain ⟨table, _, rfl⟩ := readFileWith_eq.1 read; exact ⟨table, narrow?_widen table⟩

theorem readFileWith_sound {collection : List Mixed.CheckedRecordCodec}
    (sound : ∀ checked ∈ collection, checked.Sound) {observation : ObservationLimits}
    {input : KBytes} {wide : Table} {slots : List (Option Nat)}
    (read : readFileWith collection observation input = .ok (wide, slots)) :
    WholeWireWith (collection.map (·.record)) observation input wide slots := by
  obtain ⟨table, narrow, rfl⟩ := readFileWith_eq.1 read
  exact ⟨table, Mixed.readFileWith_sound sound narrow, rfl⟩

theorem readFileWith_complete {collection : List Mixed.CheckedRecordCodec}
    {admit : Mixed.CheckedRecordCodec → Mixed.RecordAdmission}
    (complete : ∀ checked ∈ collection, checked.CompleteOn (admit checked))
    {observation : ObservationLimits}
    (named : ∀ checked ∈ collection, checked.record.Named observation.ipc)
    {input : KBytes} {table : AbstractTable} {slots : List (Option Nat)}
    (wire : Mixed.WholeWireWith (collection.map (·.record)) observation input table slots)
    (admitted : ∀ block ∈ wire.footer.blocks, ∀ rows codec checked,
      Mixed.lookupChecked collection codec = some checked →
      checked.record.Wire input wire.schema.size wire.footer.fields block rows →
      admit checked input wire.schema.size wire.footer.fields block rows) :
    readFileWith collection observation input = .ok (widen table, slots) :=
  readFileWith_eq.2 ⟨table, Mixed.readFileWith_complete complete named wire admitted, rfl⟩

/-- The default collection, widened. -/
theorem readFileWith_standard_complete {limits : Mixed.Limits} {input : KBytes}
    {table : AbstractTable} {slots : List (Option Nat)}
    (wire : Mixed.WholeWireWith (Mixed.standardRecordCodecs limits) limits.observation input
      table slots)
    (lz4 : ∀ block ∈ wire.footer.blocks, ∀ rows,
      (Mixed.lz4Record limits).Wire input wire.schema.size wire.footer.fields block rows →
      Mixed.lz4Admitted input wire.schema.size wire.footer.fields block rows)
    (zstd : ∀ block ∈ wire.footer.blocks, ∀ rows,
      Mixed.zstdAdmitted limits input wire.schema.size wire.footer.fields block rows) :
    readFileWith (Mixed.standardChecked limits) limits.observation input =
      .ok (widen table, slots) :=
  readFileWith_eq.2 ⟨table, Mixed.readFileWith_standard_complete wire lz4 zstd, rfl⟩

end Silmaril.Formats.Feather.V2.Wide
