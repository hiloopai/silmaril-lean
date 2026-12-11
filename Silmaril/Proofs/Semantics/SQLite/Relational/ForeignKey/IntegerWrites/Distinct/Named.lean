module

public import Silmaril.Semantics.SQLite.Relational.ForeignKey.IntegerWrites.Distinct.Defs
import Silmaril.Semantics.SQLite.Relational.ForeignKey.IntegerWrites.Thms

public section

namespace Silmaril.Proofs.SQLite.Relational.ForeignKey.IntegerWrites.Distinct

open Silmaril.SQLite.Relational
open Silmaril.SQLite.Relational.ForeignKey
open Silmaril.SQLite.Relational.ForeignKey.IntegerWrites (model sem parent Engine)
open Silmaril.SQLite.Relational.ForeignKey.IntegerWrites.Distinct
open Silmaril.Relational.ForeignKey (Valid total)

theorem parse_iff (table : String) (n : Name) : Name.parse table = some n ↔ table = n.table := by
  cases n <;> by_cases h : table = "p" <;> simp [Name.parse, Name.table, h]

theorem resolved (d : Store) (n : Name) :
    d.snapshot.tables (key n).parentTable = some ⟨parent, d.atParent n⟩ ∧
    (key n).resolveParent parent = some cols ∧ resolve (explicit (key n)) parent [] = some cols := by
  cases n <;> exact ⟨rfl, by decide, by decide⟩

theorem schema_valid (d : Store) : SchemaValid d.snapshot.catalog := by
  intro name schema found k mem
  simp only [Snapshot.catalog, Store.snapshot, Silmaril.Relational.Database.Packed.catalog] at found
  split at found
  · cases found
    change k ∈ [key .p, key .q] at mem
    have good (n : Name) : WellFormed d.snapshot.catalog (explicit (key n)) := by
      refine ⟨parent, [], ?_, ?_⟩
      · cases n <;> rfl
      · simp [(resolved d n).2.2]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> apply good
  · cases parse : Name.parse name <;> simp [parse] at found
    subst schema
    exact False.elim (List.not_mem_nil mem)

theorem catalog_iff (timing : Timing) (d : Store) :
    d.snapshot.ForeignKeysValid ↔ Valid (engine timing).edges d := by
  have holds (n : Name) : (key n).holds d.snapshot.tables d.c = true ↔
      rel.Holds d.c.rows (d.atParent n).rows :=
    catalog_holds_iff _ d.c (d.atParent n) (key n) cols (resolved d n).1 (resolved d n).2.1
  constructor
  · intro h
    have checks := h "c" child d.c rfl
    change refs.all _ = true at checks
    have both (n : Name) := (holds n).mp (List.all_eq_true.mp checks (key n)
      (by cases n <;> simp [refs]))
    intro e mem
    simp only [engine, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> apply both
  · intro h name schema table found
    simp only [Store.snapshot] at found
    split at found
    · cases found
      change refs.all _ = true
      have both (n : Name) := (holds n).mpr (h (link timing n) (by cases n <;> simp [engine]))
      simp [refs, both]
    · cases parse : Name.parse name <;> simp only [parse, Option.map_none, Option.map_some] at found
      · contradiction
      · cases found
        rfl

theorem parent_local {d : Store} {x : Move d} (name : String) (op : ParentOp)
    (generated : generate d (.parent name op) = .ok x) :
    ∃ n, (key n).parentTable = name ∧ x.after.c = d.c ∧
      ∀ other ≠ n, x.after.atParent other = d.atParent other ∧ x.delta other = 0 := by
  cases parse : Name.parse name with
  | none => simp [generate, parse] at generated
  | some n =>
    refine ⟨n, ((parse_iff name n).mp parse).symm, ?_⟩
    cases result : parentEdit d n op <;> simp [generate, parse, result, Functor.map, Except.map] at generated
    subst x
    constructor
    · cases n <;> rfl
    · intro other different
      cases n <;> cases other <;> first | contradiction | exact ⟨rfl, rfl⟩

theorem parent_total (timing : Timing) {d : Store} {x : Move d} (n : Name) (op : ParentOp)
    (generated : generate d (.parent n.table op) = .ok x) :
    (total (engine timing).edges x.after : Int) - total (engine timing).edges d = x.delta n := by
  obtain ⟨m, named, _, other⟩ := parent_local n.table op generated
  have target : m = n := by cases m <;> cases n <;> simp_all [key, Name.table]
  subst m
  have delta (k : Name) : x.delta k =
      ((link timing k).count x.after : Int) - (link timing k).count d :=
    (x.observe k).delta_eq
  simp only [engine, total, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  cases n with
  | p =>
    have h := (other .q (by decide)).2
    rw [delta] at h ⊢
    omega
  | q =>
    have h := (other .p (by decide)).2
    rw [delta] at h ⊢
    omega

end Silmaril.Proofs.SQLite.Relational.ForeignKey.IntegerWrites.Distinct
