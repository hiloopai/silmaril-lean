module

public import Silmaril.Semantics.SQLite.Relational.ForeignKey.IntegerWrites.Composite.Sibling.Defs
public import Silmaril.Semantics.SQLite.Relational.ForeignKey.Statement.Planned.Thms
import Silmaril.Semantics.SQLite.Relational.ForeignKey.IntegerWrites.Cascade.Thms

public section

namespace Silmaril.Proofs.SQLite.Relational.ForeignKey.IntegerWrites.Composite.Sibling

open Silmaril.SQLite.Relational
open Silmaril.SQLite.Relational.ForeignKey
open Silmaril.SQLite.Relational.ForeignKey.IntegerWrites (model sem TableEdit eraseWhere_exact)
open Silmaril.SQLite.Relational.ForeignKey.IntegerWrites.Composite
open Silmaril.SQLite.Relational.ForeignKey.IntegerWrites.Composite.Sibling
open Silmaril.Relational.ForeignKey (Valid Relation)

theorem target_unique (d : Store) (id : Int64) :
    (d.p.rows.filter (target id)).length ≤ 1 := by
  have distinct := d.p.2.2.filter (target id)
  change (d.p.rows.filter (target id)).Pairwise _ at distinct
  cases h : d.p.rows.filter (target id) with
  | nil => simp
  | cons a rest =>
    cases rest with
    | nil => simp
    | cons b tail =>
      have hitId (p) (m : p ∈ a :: b :: tail) : p.rowId? = some id := by
        rw [← h] at m
        exact beq_iff_eq.mp (List.mem_filter.mp m).2
      rw [h] at distinct
      have different := (List.pairwise_cons.mp distinct).1 b (by simp)
      simp [TableSchema.distinctRows, hitId a (by simp), hitId b (by simp)] at different

theorem null_kept (d : Store) (id : Int64) (c : TableRow model child)
    (h : c.get 0 = .null ∨ c.get 1 = .null) : removed d id c = false := by
  have exempt (rev : Bool) : (rel rev).components.any ((rel rev).childNull c) = true := by
    have ok := ((rel rev).ok_iff [] c).mpr (partial_null rev c [] h)
    simpa [Relation.ok] using ok
  simp [removed, hit, IntegerWrites.Cascade.induced, Relation.references, exempt]

theorem sibling_cascade_exact (d : Store) (id : Int64) (first : Bool)
    {depth : Nat} (room : 1 ≤ depth) : Exact d id (schedule d id first room).after := by
  refine ⟨eraseWhere_exact d.p (target id), ?_⟩
  let one := TableEdit.eraseWhere d.c (hit d id first)
  have both := (eraseWhere_exact one.after (hit d id (!first))).trans
    ((eraseWhere_exact d.c (hit d id first)).filter (fun c => !hit d id (!first) c))
  rw [List.filter_filter] at both
  have same (c) : (!hit d id (!first) c && !hit d id first c) = !removed d id c := by
    cases first <;> simp [removed, Bool.not_or, Bool.and_comm]
  simp only [same] at both
  exact both

theorem second_pass (d : Store) (id : Int64) (first : Bool) :
    ((TableEdit.eraseWhere d.c (hit d id first)).after.rows.filter (hit d id (!first))).Perm
      (d.c.rows.filter fun c => hit d id (!first) c && !hit d id first c) := by
  have select := (eraseWhere_exact d.c (hit d id first)).filter (hit d id (!first))
  rwa [List.filter_filter] at select

theorem survivors_valid {d b : Store} {id : Int64} (h : Valid edges d)
    (exactRows : Exact d id b) : Valid edges b := by
  have each (rev : Bool) : (rel rev).Holds b.c.rows b.p.rows := by
    have before : (rel rev).Holds d.c.rows d.p.rows :=
      h (link config rev) (by cases rev <;> simp [edges])
    have single := IntegerWrites.Cascade.cascade_holds (rel rev) (target id)
      exactRows.1 (.refl _) before
    intro c mem
    obtain ⟨old, kept⟩ := List.mem_filter.mp (exactRows.2.mem_iff.mp mem)
    apply single c
    refine List.mem_filter.mpr ⟨old, ?_⟩
    change (!hit d id rev c) = true
    simp [removed] at kept
    cases rev <;> simp [kept.1, kept.2]
  intro e mem
  simp only [edges, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact each true
  · exact each false

theorem clean_events (d : Store) (id : Int64) (first : Bool)
    {depth : Nat} (room : 1 ≤ depth) (initial : Valid edges d) :
    (plan config (schedule d id first room)).events = [⟨false, 0⟩, ⟨false, 0⟩] := by
  have after := survivors_valid initial (sibling_cascade_exact d id first room)
  have zero (b : Store) (h : Valid edges b) (rev : Bool) : (link config rev).count b = 0 :=
    ((link config rev).relation.count_zero_iff _ _).mpr
      (h (link config rev) (by cases rev <;> simp [edges]))
  rw [Silmaril.Relational.ForeignKey.Plan.events_eq]
  simp only [Silmaril.Relational.ForeignKey.changes, List.map_cons, List.map_nil,
    zero _ initial, zero _ after]
  rfl

theorem sibling_statement (s : Connection Store) (id : Int64) (first : Bool)
    {depth : Nat} (room : 1 ≤ depth)
    (on : s.enabled = true) (openTx : s.tx.isSome = true) (mode : s.force = false)
    (tracked : Tracks edges s.current.counters s.current.db) (initial : Valid edges s.current.db) :
    let x := schedule s.current.db id first room
    ∃ t, s.statement x.after (plan config x).events = some t ∧
      t.current.db = x.after ∧ t.tx = s.tx ∧ Valid edges t.current.db ∧
      t.current.counters.pending = 0 ∧ t.commit.isSome = true := by
  let x := schedule s.current.db id first room
  have after : Valid edges x.after :=
    survivors_valid initial (sibling_cascade_exact _ id first room)
  obtain ⟨gate, installed⟩ :=
    statement_of_plan (edges := edges) (plan config x) on openTx mode tracked initial
  obtain ⟨t, accepted⟩ := Option.isSome_iff_exists.mp (gate.mpr after)
  obtain ⟨⟨db, tx, pending⟩, commit⟩ := installed t accepted
  exact ⟨t, accepted, db, tx, db.symm ▸ after, pending, commit.mpr (by change Valid [] _; simp [Valid])⟩

end Silmaril.Proofs.SQLite.Relational.ForeignKey.IntegerWrites.Composite.Sibling
