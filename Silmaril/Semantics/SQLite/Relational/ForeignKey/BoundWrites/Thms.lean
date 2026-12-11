module

public import Silmaril.Semantics.SQLite.Relational.ForeignKey.BoundWrites.Defs
public import Silmaril.Semantics.SQLite.Relational.ForeignKey.IntegerWrites.Thms
public import Silmaril.Semantics.SQLite.Relational.ForeignKey.Resolved.Thms
import Silmaril.Proofs.Semantics.SQLite.Relational.ForeignKey.BoundWrites.Admission

/-! Declaration, lookup and executor agreement for the admitted integer profile. -/

public section

namespace Silmaril.SQLite.Relational.ForeignKey.BoundWrites

open IntegerWrites
open Silmaril.Relational.ForeignKey (changes)

variable {L : Resolved.Language} {s : Resolved.Schema L} {ds : Declarations} (r : Ready s ds)

theorem prepare_iff (schema : Resolved.Schema L) (decls : Declarations) :
    (prepare? schema decls).isSome = true ↔ Nonempty (Ready schema decls) :=
  Proofs.SQLite.Relational.ForeignKey.BoundWrites.prepare_iff schema decls

/-- The same resolved tables admit every policy if the supplied FK
declaration changes. The policy cannot be recovered from these tables. -/
theorem policy_independent (r : Ready s ds) (p : Policy) :
    (prepare? s [("c", explicit fk p)]).isSome = true :=
  (prepare_iff _ _).mpr ⟨⟨p, rfl, r.bound, r.pair, r.only, r.selected, r.fits⟩⟩

/-- The D2 catalog is fixed across all row writes. -/
theorem selected (d : Store) :
    Binding.fromCatalog? s d.snapshot.catalog "c" 0 = some r.bound :=
  r.selected

theorem declaration_agrees (owner : String) (decl : Declaration (Fin 1))
    (input : ds = [(owner, decl)]) :
    Binding.lookup? s IntegerWrites.child owner decl.child decl.parentTable decl.parentColumns = some r.bound ∧
      resolve decl parent [] = some pairs ∧ r.config.policy = decl.policy :=
  Proofs.SQLite.Relational.ForeignKey.BoundWrites.declaration_agrees r owner decl input

theorem config_of (p : Policy) (decl : ds = [("c", explicit fk p)]) :
    r.config = { policy := p } :=
  Proofs.SQLite.Relational.ForeignKey.BoundWrites.config_of r p decl

theorem check_iff (cached : Config) :
    (r.check? cached).isSome = true ↔ cached = r.config :=
  Proofs.SQLite.Relational.ForeignKey.BoundWrites.check_iff r cached

theorem validate_iff (cached : Config) :
    validate? s ds cached = some r ↔ prepare? s ds = some r ∧ cached = r.config :=
  Proofs.SQLite.Relational.ForeignKey.BoundWrites.validate_iff r cached

theorem comparison (c : Child) (p : Parent) :
    r.compare c p = compareChild (.strict .integer) none (c.get 0) (p.get 0) :=
  Proofs.SQLite.Relational.ForeignKey.BoundWrites.comparison r c p

theorem satisfaction_iff (d : Store) :
    fk.holds d.snapshot.tables d.c = true ↔
      ∀ c ∈ d.c.rows, model.isNull (c.get 0) = true ∨
        ∃ p ∈ d.p.rows, model.isNull (p.get 0) = false ∧ r.compare c p = some true :=
  Proofs.SQLite.Relational.ForeignKey.BoundWrites.satisfaction_iff r d

/-- A discrepancy in either action, timing or the default prevents reuse. -/
theorem mismatch (cached : Config) (p : Policy) (decl : ds = [("c", explicit fk p)])
    (different : cached ≠ { policy := p }) : validate? s ds cached = none := by
  cases h : validate? s ds cached with
  | none => rfl
  | some a => exact False.elim (different (((validate_iff a cached).mp h).2.trans (config_of a p decl)))

/-- Exact equality includes every refusal as well as all accepted successors. -/
theorem write_of (p : Policy) (decl : ds = [("c", explicit fk p)]) (conn : Connection Store) (op : Op) :
    r.write conn op = write { policy := p } conn op := by
  rw [Ready.write, config_of r p decl]

theorem write_iff (a b : Connection Store) (op : Op) :
    r.write a op = .ok b ↔
      ∃ x, generate r.config a.enabled a.force a.current.db op = .ok x ∧
        a.statement x.after (changes [link r.policy] a.current.db x.after) = some b :=
  IntegerWrites.write_iff r.config a b op

theorem commit_holds (a b u : Connection Store) (ops : List Op)
    (initial : Tracks [link r.policy] a.current.counters a.current.db)
    (on : a.enabled = true) (written : ops.foldlM r.write a = .ok b) (committed : b.commit = some u) :
    fk.holds u.current.db.snapshot.tables u.current.db.c = true :=
  IntegerWrites.commit_holds r.config a b ops u initial on written committed

end Silmaril.SQLite.Relational.ForeignKey.BoundWrites
