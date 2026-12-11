module

public import Silmaril.Formats.Sqlite.Schema.ForeignKeyImage.Defs
public import Silmaril.Formats.Sqlite.Integrity.WholeImage.Thms
public import Silmaril.Semantics.SQLite.Relational.Schema.ForeignKeySource.Thms
import Silmaril.Proofs.Formats.Sqlite.Schema.ForeignKeyImage.Projection

/-! Coverage and identity relative to the shared physical readers.
Admission alone says nothing about the initial foreign-key count. -/

public section

namespace Silmaril.Formats.Sqlite.Schema.ForeignKeyImage

open Integrity (Cell SchemaRow)
open Integrity.WholeImage (Snapshot tableCells?)
open BTree.Wire.Tree (assembleImage)
open Silmaril.SQLite.Relational Silmaril.SQLite.Relational.ForeignKey Resolved

variable {file : Bytes} {limits : BTree.Wire.Tree.Limits} {s : Snapshot file limits}
variable {L M : Language} {schema : Resolved.Schema L} {other : Resolved.Schema M}

theorem inspect_iff :
    (inspect? s schema).isSome = true ↔ Nonempty (Bound s schema) :=
  Proofs.Formats.Sqlite.Schema.ForeignKeyImage.inspect_iff

/-- With admissible resolved tables, any recognized pair with checked
populations is sufficient. No additional premise about FK satisfaction. -/
theorem inspect_of_source (k : Catalog s) (collected : catalog? s = some k)
    (pol : Policy) (sql : k.sources = ForeignKeySource.source pol)
    (db : IntegerWrites.Store) (rows : store? k = some db)
    {ds : BoundWrites.Declarations} (r : BoundWrites.Ready schema ds) :
    (inspect? s schema).isSome = true := by
  obtain ⟨a⟩ := (BoundWrites.prepare_iff _ _).mp (BoundWrites.policy_independent r pol)
  have hd := (ForeignKeySource.declarations?_iff k.sources _).mpr ⟨pol, sql, rfl⟩
  exact inspect_iff.mpr ⟨⟨k, collected, _, hd, a, db, rows⟩⟩

theorem wrong_count (h : s.forest.objects.length ≠ 2) : inspect? s schema = none := by
  cases inspect? s schema with
  | none => rfl
  | some b => exact False.elim (h b.catalog.complete.length_eq)

theorem Catalog.provenance (k : Catalog s) :
    File.parse? file = some s.free.image ∧
      assembleImage s.free.image 1 limits = .ok s.forest.schema.assembly ∧
      assembleImage s.free.image k.c.2.assembly.root limits = .ok k.c.2.assembly ∧
      assembleImage s.free.image k.p.2.assembly.root limits = .ok k.p.2.assembly :=
  ⟨s.parsed, s.forest.schemaRoot ▸ s.forest.schema.read, k.c.2.read, k.p.2.read⟩

/-- Every page-1 record contributes exactly once. The two statements
retain their original text, including whitespace. -/
theorem Catalog.coverage (k : Catalog s) {cells : List Cell}
    (read : tableCells? s.forest.schema.assembly = some cells) :
    cells.Perm [k.c.1, k.p.1] ∧
      (cells.map fun cell => (SchemaRow.ofRecord? cell.record).map fun r => (r.name, some r.sql)).Perm
        (k.sources.map some) :=
  Proofs.Formats.Sqlite.Schema.ForeignKeyImage.coverage k read

theorem Bound.populations (b : Bound s schema) :
    ∃ cs ps, tableCells? b.catalog.c.2.assembly = some cs ∧
      tableCells? b.catalog.p.2.assembly = some ps ∧
      List.Forall₂ (fun cell row => child? cell = some row) cs b.db.c.rows ∧
      List.Forall₂ (fun cell row => parent? cell = some row) ps b.db.p.rows :=
  Proofs.Formats.Sqlite.Schema.ForeignKeyImage.populations b

theorem Bound.source (b : Bound s schema) :
    b.catalog.sources = ForeignKeySource.source b.ready.config.policy ∧
      b.declarations = ForeignKeySource.declarations b.ready.config.policy :=
  ForeignKeySource.ready_source b.ready b.recognized

/-- Even alternative admissible resolved metadata cannot change the policy,
default or either population for this snapshot. -/
theorem Bound.unique (b : Bound s schema) (a : Bound s other) :
    b.ready.config = a.ready.config ∧ b.db = a.db :=
  Proofs.Formats.Sqlite.Schema.ForeignKeyImage.unique b a

/-- A cached policy can be reused exactly when its entire source matches,
and no non-NULL default has been introduced. -/
theorem Bound.cache_iff (b : Bound s schema) (cfg : IntegerWrites.Config) :
    (b.ready.check? cfg).isSome = true ↔
      b.catalog.sources = ForeignKeySource.source cfg.policy ∧ cfg.defaultKey = none := by
  rw [BoundWrites.check_iff, b.source.1, ForeignKeySource.source_injective.eq_iff]
  cases cfg
  simp [BoundWrites.Ready.config, eq_comm]

/-- The whole-source policy determines the modeled editor, including
statement refusals. The connection and its settings remain explicit. -/
theorem Bound.write_of (b : Bound s schema) (pol : Policy)
    (sql : b.catalog.sources = ForeignKeySource.source pol)
    (a : Connection IntegerWrites.Store) (op : IntegerWrites.Op) :
    b.ready.write a op = IntegerWrites.write { policy := pol } a op := by
  have eq := ForeignKeySource.source_injective (b.source.1.symm.trans sql)
  exact BoundWrites.write_of b.ready pol (eq ▸ b.source.2) a op

theorem Bound.satisfaction_iff (b : Bound s schema) :
    IntegerWrites.fk.holds b.db.snapshot.tables b.db.c = true ↔
      ∀ c ∈ b.db.c.rows, IntegerWrites.model.isNull (c.get 0) = true ∨
        ∃ p ∈ b.db.p.rows, IntegerWrites.model.isNull (p.get 0) = false ∧ b.ready.compare c p = some true :=
  BoundWrites.satisfaction_iff b.ready b.db

/-- The zero counters needed for a fresh tracked run are justified
exactly when the initial FK holds. -/
theorem Bound.zero_tracks_iff (b : Bound s schema) :
    Tracks [IntegerWrites.link b.ready.policy] {} b.db ↔
      IntegerWrites.fk.holds b.db.snapshot.tables b.db.c = true := by
  rw [tracks_initial, IntegerWrites.catalog_satisfied]
  simp only [Silmaril.Relational.ForeignKey.Valid, List.mem_singleton, forall_eq]
  rfl

/-- A modeled run starts from precisely the checked image population.
The caller must establish the initial FK and supply the enabled connection. -/
theorem Bound.commit_holds (b : Bound s schema) (a t u : Connection IntegerWrites.Store)
    (ops : List IntegerWrites.Op) (start : a.current = { db := b.db })
    (clean : IntegerWrites.fk.holds b.db.snapshot.tables b.db.c = true)
    (on : a.enabled = true) (written : ops.foldlM b.ready.write a = .ok t)
    (committed : t.commit = some u) :
    IntegerWrites.fk.holds u.current.db.snapshot.tables u.current.db.c = true :=
  BoundWrites.commit_holds b.ready a t u ops (by rw [start]; exact b.zero_tracks_iff.mpr clean)
    on written committed

end Silmaril.Formats.Sqlite.Schema.ForeignKeyImage
