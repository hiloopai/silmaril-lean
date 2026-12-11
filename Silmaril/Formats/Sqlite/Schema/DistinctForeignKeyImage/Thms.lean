module

public import Silmaril.Formats.Sqlite.Schema.DistinctForeignKeyImage.Defs
public import Silmaril.Formats.Sqlite.Integrity.WholeImage.Thms
public import Silmaril.Semantics.SQLite.Relational.ForeignKey.IntegerWrites.Distinct.Thms
import Silmaril.Proofs.Formats.Sqlite.Schema.DistinctForeignKeyImage.Projection

public section

namespace Silmaril.Formats.Sqlite.Schema.DistinctForeignKeyImage

open Integrity (Cell SchemaRow)
open Integrity.WholeImage (Snapshot tableCells?)
open BTree.Wire.Tree (assembleImage)
open Silmaril.SQLite.Relational Silmaril.SQLite.Relational.ForeignKey IntegerWrites
open Resolved.ForeignKeySource (Sources)

theorem roundtrip (a : Profile) : recognize? a.sources = some a := by
  rcases a with ⟨o, p, q⟩
  cases o <;> cases p <;> cases q <;> rfl

theorem recognize_iff (rows : Sources) (a : Profile) :
    recognize? rows = some a ↔ rows = a.sources := by
  refine ⟨fun h => ?_, fun h => h ▸ roundtrip a⟩
  unfold recognize? at h
  simpa only [beq_iff_eq] using List.find?_some h

theorem refusal_iff (rows : Sources) : recognize? rows = none ↔ ∀ a : Profile, rows ≠ a.sources := by
  simp [Option.eq_none_iff_forall_not_mem, recognize_iff]

variable (a : Profile) (n : Distinct.Name)

/-- Whole lists, including multiplicity. Neither order adds or drops a key. -/
theorem Profile.complete :
    (a.names.map Distinct.key).Perm Distinct.child.foreignKeys ∧
      (a.names.map (Distinct.link a.timing)).Perm (Distinct.engine a.timing).edges := by
  rcases a with ⟨_ | _, p, q⟩
  · exact ⟨.refl _, .refl _⟩
  · exact ⟨.swap .., .swap ..⟩

/-- Look up the same named declaration in source and pinned diagnostic
order, and its key and edge in the editor's fixed catalog order. -/
theorem Profile.positions :
    a.declarations[a.slot n]? = some ("c", a.decl n) ∧
      a.declarations.reverse[a.fkid n]? = some ("c", a.decl n) ∧
      Distinct.child.foreignKeys[engineSlot n]? = some (Distinct.key n) ∧
      (Distinct.engine a.timing).edges[engineSlot n]? = some (Distinct.link a.timing n) := by
  rcases a with ⟨_ | _, p, q⟩ <;> cases n <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- Matching the entire key and owner, independently of list position,
recovers exactly the policy used by the executor. -/
theorem Profile.by_key :
    (a.declarations.filter fun (owner, d) =>
      owner == "c" && d.child.columns == [0] && d.parentTable == n.table &&
        d.parentColumns.map (·.columns) == some ["id"]) = [("c", a.decl n)] := by
  rcases a with ⟨_ | _, p, q⟩ <;> cases n <;> rfl

/-- A declaration resolves to the named population and its alias.
The very same declaration, policy and column pairing define the edge. -/
theorem Profile.resolved (db : Distinct.Store) :
    db.snapshot.tables (a.decl n).parentTable = some ⟨parent, db.atParent n⟩ ∧
      (Distinct.key n).resolveParent parent = some Distinct.cols ∧
      resolve (a.decl n) parent [] = some Distinct.cols ∧
      Distinct.link a.timing n = edge (child := Distinct.child) (parent := parent) model sem
        (a.decl n) Distinct.cols (fun d => d.c.rows) (fun d => (d.atParent n).rows) :=
  ⟨(Distinct.resolved db n).1, (Distinct.resolved db n).2.1, (Distinct.resolved db n).2.2, rfl⟩

theorem Profile.reports_eq (db : Distinct.Store) :
    a.reports db n = some ((Distinct.rel.violations db.c.rows (db.atParent n).rows).map
      fun c => Diagnostic.mk "c" c.rowId? n.table (a.fkid n)) := by
  unfold Profile.reports diagnostics
  rw [(a.resolved n db).1]
  simp only [List.filterMap_nil, (a.resolved n db).2.2.1]; rfl

/-- Reversing the clauses changes positions but preserves both the named
declaration and the whole executor, including refusals on identical inputs. -/
theorem Profile.swapped :
    a.swap.declarations = a.declarations.reverse ∧ a.swap.fkid n ≠ a.fkid n ∧
      a.swap.decl n = a.decl n ∧ a.swap.timing n = a.timing n ∧
      Distinct.engine a.swap.timing = Distinct.engine a.timing := by
  rcases a with ⟨_ | _, p, q⟩ <;> cases n <;> exact ⟨rfl, by decide +revert, rfl, rfl, rfl⟩

/-- After a locally valid edit, the executor gate is precisely the
immediate sum computed in source order, unless deferral is forced. -/
theorem Profile.statement_gate (conn : Connection Distinct.Store)
    (op : Distinct.Op) (x : Distinct.Move conn.current.db)
    (generated : Distinct.generate conn.current.db op = .ok x)
    (on : conn.enabled = true) (tx : conn.tx.isSome = true)
    (fresh : conn.current.counters.immediate = 0) :
    ((Distinct.engine a.timing).write conn op).isOk = true ↔ conn.force = true ∨
      (if (a.decl a.first).policy.deferred then 0 else x.delta a.first) +
      (if (a.decl a.second).policy.deferred then 0 else x.delta a.second) = 0 := by
  rw [Distinct.statement_gate a.timing conn op x generated on tx fresh]
  rcases a with ⟨_ | _, p, q⟩
  · rfl
  · rw [Int.add_comm]; rfl

/-- A double miss with mixed timing has no modeled successor. This
says nothing about SQLite's transaction state after the refusal. -/
theorem Profile.mixed_refusal (conn : Connection Distinct.Store)
    (op : Distinct.Op) (x : Distinct.Move conn.current.db)
    (generated : Distinct.generate conn.current.db op = .ok x)
    (on : conn.enabled = true) (tx : conn.tx.isSome = true)
    (fresh : conn.current.counters.immediate = 0) (fixed : conn.force = false)
    (mixed : a.pDeferred ≠ a.qDeferred) (p : x.delta .p = 1) (q : x.delta .q = 1) :
    ((Distinct.engine a.timing).write conn op).isOk = false := by
  rw [Bool.eq_false_iff, Ne, Distinct.statement_gate a.timing conn op x generated on tx fresh]
  simp only [fixed, Profile.timing, p, q]
  cases hp : a.pDeferred <;> cases hq : a.qDeferred <;> simp_all

variable {file : Bytes} {limits : BTree.Wire.Tree.Limits} {s : Snapshot file limits}

theorem Catalog.provenance (k : Catalog s) :
    File.parse? file = some s.free.image ∧
      assembleImage s.free.image 1 limits = .ok s.forest.schema.assembly ∧
      assembleImage s.free.image k.c.2.assembly.root limits = .ok k.c.2.assembly ∧
      ∀ target, assembleImage s.free.image (k.target target).2.assembly.root limits =
        .ok (k.target target).2.assembly :=
  ⟨s.parsed, s.forest.schemaRoot ▸ s.forest.schema.read, k.c.2.read, fun t => (k.target t).2.read⟩

theorem Catalog.coverage (k : Catalog s) {cells : List Cell}
    (read : tableCells? s.forest.schema.assembly = some cells) :
    cells.Perm [k.c.1, k.p.1, k.q.1] ∧
      (cells.map fun cell => (SchemaRow.ofRecord? cell.record).map fun r => (r.name, some r.sql)).Perm
        (k.sources.map some) :=
  Proofs.Formats.Sqlite.Schema.DistinctForeignKeyImage.coverage k read

theorem child_preserved (cell : Cell) (r : TableRow model Distinct.child) (h : child? cell = some r) :
    ∃ x, ForeignKeyImage.child? cell = some x ∧ r.rowId? = x.rowId? ∧ r.get 0 = x.get 0 := by
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨x, hx, rfl, rfl⟩

theorem Bound.populations (b : Bound s) :
    (∃ cs, tableCells? b.catalog.c.2.assembly = some cs ∧
      List.Forall₂ (fun cell row => child? cell = some row) cs b.db.c.rows) ∧
    ∀ n, ∃ ps, tableCells? (b.catalog.target n).2.assembly = some ps ∧
      List.Forall₂ (fun cell row => ForeignKeyImage.parent? cell = some row) ps (b.db.atParent n).rows :=
  Proofs.Formats.Sqlite.Schema.DistinctForeignKeyImage.populations b

theorem inspect_iff :
    (inspect? s).isSome = true ↔
      ∃ k a db, catalog? s = some k ∧ recognize? k.sources = some a ∧ store? k = some db :=
  Proofs.Formats.Sqlite.Schema.DistinctForeignKeyImage.inspect_iff

theorem Bound.source (b : Bound s) : b.catalog.sources = b.profile.sources :=
  (recognize_iff _ _).mp b.recognized

theorem Bound.unique (b c : Bound s) : b.profile = c.profile ∧ b.db = c.db := by
  have h := Option.some.inj (b.collected.symm.trans c.collected)
  exact ⟨Option.some.inj (b.recognized.symm.trans (h.symm ▸ c.recognized)),
    Option.some.inj (b.populated.symm.trans (h.symm ▸ c.populated))⟩

/-- Compare two admitted images by their whole statements. This equates
the modeled editor, without assuming the images contain the same rows. -/
theorem Bound.swapped {bytes : Bytes} {lim : BTree.Wire.Tree.Limits} {t : Snapshot bytes lim}
    (b : Bound s) (c : Bound t) (sql : c.catalog.sources = b.profile.swap.sources) :
    c.engine = b.engine ∧ ∀ target, c.profile.fkid target ≠ b.profile.fkid target := by
  have h : c.profile = b.profile.swap :=
    Option.some.inj (c.recognized.symm.trans ((recognize_iff _ _).mpr sql))
  simp only [Bound.engine, h]
  exact ⟨(b.profile.swapped .p).2.2.2.2, fun target => (b.profile.swapped target).2.1⟩

theorem Bound.zero_tracks_iff (b : Bound s) :
    Tracks b.engine.edges {} b.db ↔ b.db.snapshot.ForeignKeysValid :=
  (tracks_initial _ _).trans (Distinct.catalog_iff _ _).symm

theorem Bound.commit_catalog (b : Bound s) (start t u : Connection Distinct.Store)
    (ops : List Distinct.Op) (initial : start.current = { db := b.db })
    (clean : b.db.snapshot.ForeignKeysValid) (on : start.enabled = true)
    (written : b.engine.writeAll start ops = .ok t) (committed : t.commit = some u) :
    u.current.db.snapshot.ForeignKeysValid :=
  Distinct.commit_catalog b.profile.timing start t u ops
    (by rw [initial]; exact b.zero_tracks_iff.mpr clean) on written committed

end Silmaril.Formats.Sqlite.Schema.DistinctForeignKeyImage
