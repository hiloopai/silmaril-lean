module

public import Silmaril.Formats.Feather.Lattice.Lossless.Dictionary.Defs
import Silmaril.Formats.Feather.V2.Dictionary.Traversal.Thms
import Silmaril.Formats.Feather.V2.Dictionary.Records.Thms
import Silmaril.Formats.Arrow.Events.Projection.Thms
import Silmaril.Semantics.Relational.Scan.Thms
import Silmaril.Semantics.Relational.Table.Thms

namespace Silmaril.Proofs.Formats.Feather.Lattice.Lossless.Dictionary

open Silmaril.Formats Silmaril.Relational
open Arrow.Dictionary (Field)
open Arrow.Dictionary.File (BatchError)
open Arrow.Dictionary.Stream (Batch Indices DictionaryValues referenceExpand referenceCell)
open Arrow.RowFilter (Scalar)
open Silmaril.Formats.Feather.V2.Dictionary
open Silmaril.Formats.Feather.Lattice.Lossless.Dictionary
open Updates (Entry)

variable {limits : Arrow.Dictionary.File.Delta.Limits} {input : KBytes}
  {f : Field} {hs : List Entry} {dict : DictionaryValues} {bs : List Batch} {stop : Option BatchError}

private theorem replay (w : Source limits input f hs dict bs stop) :
    Traversal.Replay limits.file.ipc input f dict hs bs stop := by
  cases w with
  | file _ _ _ _ _ bodies => exact bodies

public theorem events_eq (w : Source limits input f hs dict bs stop) :
    events limits input = .ok ⟨schema f, trace f bs stop⟩ := by
  cases w with
  | file framing updates records values more bodies =>
    obtain ⟨ix, op, foot, _, _, obs⟩ := Traversal.observed framing updates records values more bodies
    simp only [events, op, Except.mapError, Except.map, obs]
    rw [foot]

public theorem opening_iff (e : Arrow.Dictionary.File.Delta.OpenError) :
    events limits input = .error (.opening e) ↔ Arrow.Dictionary.File.Delta.readIndex limits input = .error e := by
  unfold events
  cases Arrow.Dictionary.File.Delta.readIndex limits input <;> simp [Except.mapError, Except.map]

public theorem header_error {foot : Arrow.Dictionary.DeltaFileFooter} {base : Entry} {adds : List Entry}
    {budget : Arrow.Dictionary.File.Delta.Internal.Budget} {e : Arrow.Dictionary.File.OpenError}
    (w : Framing.FileAt limits input foot)
    (updates : Updates.Replay limits.file.ipc input foot.field false 0 (Updates.initial limits)
      (foot.base :: foot.deltas) (.ok (base :: adds, budget)))
    (bad : Records.Replay limits.file.ipc input foot.field 0 limits.file.totalRows foot.records (.error e)) :
    events limits input = .error (.opening (.file e)) := by
  exact (opening_iff _).mpr (Records.opening_error w updates bad).2

public theorem failed {e : BatchError} (w : Source limits input f hs dict bs (some e)) :
    (trace f bs (some e)).termination = .readError (.reading bs.length e) ∧
      ∃ h, hs[bs.length]? = some h ∧ e.offset = h.1.offset := by
  exact ⟨rfl, (Traversal.boundary (replay w)).2 e rfl⟩

public theorem flattened (f : Field) (bs : List Batch) (stop : Option BatchError) :
    (trace f bs stop).rows = (flat bs).map (row f) := by
  simp [Arrow.Events.Trace.rows, trace, batch, flat, List.flatMap_map, List.map_flatMap]

public theorem shape (w : Source limits input f hs dict bs stop) :
    let t := trace f bs stop
    let cuts := (Records.cuts hs).take bs.length
    t.batches.map (·.rowCount) = cuts ∧ t.collect.table.rowCount = cuts.sum ∧
      (t.termination = .eos ↔ bs.length = hs.length) ∧
      ∀ b ∈ bs, referenceExpand dict b.indices = some b.values := by
  obtain ⟨_, counts, lookup⟩ := Traversal.cuts (replay w)
  have cuts : (trace f bs stop).batches.map (·.rowCount) = (Records.cuts hs).take bs.length := by
    simpa [trace, batch, List.map_map, Function.comp_def, AlignedColumns.ofRows] using counts
  refine ⟨cuts, ?_, ?_, lookup⟩
  · simp [Scan.Observation.rowCount, Arrow.Events.Trace.collect, Arrow.Events.Trace.rows, ← cuts]
  · obtain ⟨complete, failed⟩ := Traversal.boundary (replay w)
    cases stop with
    | none => simp [trace, terminal, complete rfl]
    | some e =>
      obtain ⟨h, pos, _⟩ := failed e rfl
      have lt := (List.getElem?_eq_some_iff.mp pos).1
      simp [trace, terminal, Nat.ne_of_lt lt]

private theorem schema_inj {f g : Field} (h : schema f = schema g) : f = g := by
  have labels := congrArg (fun sig : Signature => List.ofFn sig.kind) h
  simpa [schema] using labels

private theorem row_inj (f : Field) : Function.Injective (row f) := by
  intro x y eq
  exact congrFun eq (0 : Fin 1)

public theorem agreement {lim : Arrow.Dictionary.File.Delta.Limits} {data : KBytes}
    {g : Field} {ks : List Entry} {other : DictionaryValues} {cs : List Batch} {endAt : Option BatchError}
    (w : Source limits input f hs dict bs stop) (v : Source lim data g ks other cs endAt) :
    Arrow.Events.EventStream.Equivalent (events limits input) (events lim data) ↔
      f = g ∧ flat bs = flat cs ∧ terminal bs.length stop = terminal cs.length endAt := by
  rw [events_eq w, events_eq v]
  constructor
  · intro eq
    have same := schema_inj (Arrow.Events.EventStream.equivalent_open_schema eq)
    subst g
    obtain ⟨rows, ends⟩ := Arrow.Events.EventStream.equivalent_open_iff.mp eq
    rw [flattened, flattened] at rows
    exact ⟨rfl, (row_inj f).list_map rows, ends⟩
  · rintro ⟨rfl, rows, ends⟩
    apply Arrow.Events.EventStream.equivalent_open_iff.mpr
    exact ⟨by rw [flattened, flattened, rows], ends⟩

public theorem projected (w : Source limits input f hs dict bs stop) (p : Scan.Projection (schema f)) :
    let t := (trace f bs stop).scan p (fun _ => some true)
    let cuts := (Records.cuts hs).take bs.length
    t.rows = p.project ((flat bs).map (row f)) ∧ t.batches.map (·.rowCount) = cuts ∧
      t.collect.table.rowCount = cuts.sum ∧ t.termination = terminal bs.length stop := by
  have rows : ((trace f bs stop).scan p (fun _ => some true)).rows = p.project (trace f bs stop).rows := by
    rw [Arrow.Events.Trace.rows_scan]
    simp [Scan.Projection.scan, Scan.select]
  obtain ⟨cuts, height, _⟩ := shape w
  refine ⟨rows.trans (congrArg p.project (flattened f bs stop)),
    ((trace f bs stop).rowCounts_scan_true p).trans cuts, ?_, rfl⟩
  change ((trace f bs stop).scan p (fun _ => some true)).rows.length = _
  rw [rows, Scan.Projection.length_project]
  exact height

private theorem required_indices {ipc : Arrow.Limits} (w : Traversal.Replay ipc input f dict hs bs stop)
    (required : f.nullable = false) : ∀ b ∈ bs, none ∉ b.indices := by
  induction w with
  | done => simp
  | failed => simp
  | more body _ ih =>
    rw [List.forall_mem_cons]
    refine ⟨?_, ih⟩
    cases body with
    | valid col _ =>
      cases col with
      | valid _ l _ count =>
        have node := l.fits.2.2.1 (Arrow.Dictionary.Stream.Internal.indexField f, l.node)
          (by simp [l.nodes])
        have zero := count.trans (node.2.2 required)
        intro mem
        exact List.countP_eq_zero.mp zero none mem rfl

private theorem referenced_iff {xs : Indices} {ys : DictionaryValues}
    (lookup : referenceExpand dict xs = some ys) (live : none ∉ xs) :
    none ∉ ys ↔ Referenced dict xs := by
  unfold referenceExpand at lookup
  induction xs generalizing ys with
  | nil => simp_all [Referenced]
  | cons x xs ih =>
    cases x with
    | none => simp at live
    | some j =>
      rw [List.mapM_cons] at lookup
      cases head : referenceCell dict (some j) with
      | none => simp [head] at lookup
      | some y =>
        cases tail : xs.mapM (referenceCell dict) with
        | none => simp [head, tail] at lookup
        | some rest =>
          simp [head, tail] at lookup
          subst ys
          simp only [referenceCell] at head
          split at head
          · contradiction
          · have eq := ih tail (by simpa using live)
            simp only [List.mem_cons, not_or, eq, Referenced, Option.some.injEq,
              or_imp, forall_and, forall_eq, head]
            cases y <;> simp

public theorem required_iff (w : Source limits input f hs dict bs stop) (required : f.nullable = false)
    {b : Batch} (mem : b ∈ bs) :
    none ∉ b.indices ∧ (none ∉ b.values ↔ Referenced dict b.indices) := by
  have live := required_indices (replay w) required b mem
  exact ⟨live, referenced_iff ((Traversal.cuts (replay w)).2.2 b mem) live⟩

end Silmaril.Proofs.Formats.Feather.Lattice.Lossless.Dictionary
