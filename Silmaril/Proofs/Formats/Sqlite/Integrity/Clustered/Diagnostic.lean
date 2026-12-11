module
public import Silmaril.Formats.Sqlite.Integrity.Clustered.Diagnostic.Defs
import Silmaril.Formats.Sqlite.Integrity.Clustered.Thms

public section
namespace Silmaril.Proofs.Formats.Sqlite.Integrity.Clustered.Diagnostic
open Silmaril.Formats Silmaril.Formats.Sqlite Silmaril.Formats.Sqlite.Integrity
open Silmaril.Formats.Sqlite.Integrity.Clustered.Diagnostic
open Schema.Clustered (Names Binding)
open BTree.Wire.Tree (Entry Limits)

variable {file : Bytes} {limits : Limits} {s : WholeImage.Snapshot file limits}

private theorem integer_iff (v : Value) (x : Option Int64) :
    integer? v = some x ↔ v = value x := by
  constructor
  · cases v <;> intro h <;> cases h <;> rfl
  · rintro rfl; cases x <;> rfl

theorem decode_iff (xs : List Value) (t : Terms) :
    decodeTerms? xs = some t ↔ xs = t.physical := by
  rcases t with ⟨b, a, v⟩
  rcases xs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;>
    simp [decodeTerms?, Terms.physical, Option.bind_eq_some_iff, integer_iff]

theorem record_iff (e : Entry) (t : Terms) :
    record? e = some t ↔ ∃ raw xs, e = .indexRecord raw ∧ raw.head? = some 4 ∧
      Record.decode? .utf8 (Bytes.ofList raw) = some xs ∧ xs.toList = t.physical := by
  cases e <;> simp [record?, Option.bind_eq_some_iff, decode_iff]

private theorem row_eq (e : Entry) (t : Terms) (h : record? e = some t) :
    Schema.Clustered.row? e = Schema.Clustered.restore? t.physical := by
  obtain ⟨raw, xs, rfl, _, hd, hp⟩ := (record_iff _ _).mp h
  simp [Schema.Clustered.row?, hd, hp]

private theorem typed_iff (t : Terms) (r : Schema.Clustered.Row) :
    Schema.Clustered.restore? t.physical = some r ↔ t = embed r := by
  rw [Schema.Clustered.restore_iff]
  rcases t with ⟨b, a, v⟩
  rcases r with ⟨x, y, z⟩
  cases b <;> cases a <;> cases v <;> cases y <;>
    simp [Terms.physical, Schema.Clustered.Row.physical, Schema.Clustered.Row.tail, value, embed]

private theorem strict_rows {es : List Entry} {ts : List Terms}
    (h : List.Forall₂ (fun e t => record? e = some t) es ts) (rows : List Schema.Clustered.Row) :
    List.Forall₂ (fun e r => Schema.Clustered.row? e = some r) es rows ↔ ts = rows.map embed := by
  induction h generalizing rows with
  | nil => cases rows <;> simp
  | cons h hs ih => cases rows <;> simp [row_eq _ _ h, typed_iff, ih]

theorem strict_iff (b : Binding s) {ts : List Terms} (h : terms? b = some ts)
    (rows : List Schema.Clustered.Row) : b.rows? = some rows ↔ ts = rows.map embed :=
  (b.rows_iff rows).trans (strict_rows (List.mapM_eq_some_iff_forall₂.mp h) rows)

theorem split (n : Names) (k : Nat) (prev : Option Terms) (xs ys : List Terms) :
    walk n k prev (xs ++ ys) =
      walk n k prev xs ++ walk n (k + xs.length) (xs.getLast? <|> prev) ys := by
  induction xs generalizing k prev with
  | nil => simp [walk]
  | cons t ts ih =>
    rw [List.cons_append, walk, ih, walk]
    cases ts <;> simp [List.append_assoc, Nat.add_comm, Nat.add_left_comm, List.getLast?_eq_some_getLast]

private theorem filter_order (n : Names) (k : Nat) (prev : Option Terms) (t : Terms) :
    (order n k prev t).filter Report.Issue.shared = [] := by
  cases prev with
  | none => rfl
  | some _ => simp only [order]; split <;> rfl

private theorem filter_nulls (n : Names) (k : Nat) (t : Terms) :
    (nulls n k t).filter Report.Issue.shared = nulls n k t := by
  unfold nulls
  split <;> split <;> rfl

theorem quick_step (n : Names) (k : Nat) (prev : Option Terms) (t : Terms) (ts : List Terms) :
    Report.project .quick (walk n k prev (t :: ts)) =
      nulls n k t ++ Report.project .quick (walk n (k + 1) (some t) ts) := by
  simp [walk, Report.project, filter_order, filter_nulls]

theorem quick_empty (n : Names) (k : Nat) (prev : Option Terms) (ts : List Terms) :
    Report.project .quick (walk n k prev ts) = [] ↔ ∃ rows : List Schema.Clustered.Row, ts = rows.map embed := by
  induction ts generalizing k prev with
  | nil => exact ⟨fun _ => ⟨[], rfl⟩, fun _ => rfl⟩
  | cons t ts ih =>
    rw [quick_step, List.append_eq_nil_iff, ih]
    constructor
    · rintro ⟨hn, rs, he⟩
      rcases t with ⟨b, a, v⟩
      cases b <;> cases a <;> simp [nulls] at hn
      next b a => exact ⟨⟨a, v, b⟩ :: rs, by simp [embed, he]⟩
    · rintro ⟨_ | ⟨r, rs⟩, eq⟩
      · contradiction
      · obtain ⟨rfl, rfl⟩ := List.cons.inj eq
        exact ⟨rfl, rs, rfl⟩

theorem bound (n : Names) (k : Nat) (prev : Option Terms) (ts : List Terms) :
    (walk n k prev ts).length ≤ 3 * ts.length := by
  induction ts generalizing k prev with
  | nil => simp [walk]
  | cons t ts ih =>
    have ho : (order n k prev t).length ≤ 1 := by
      cases prev with
      | none => simp [order]
      | some _ => simp only [order]; split <;> simp
    have hn : (nulls n k t).length ≤ 2 := by unfold nulls; split <;> split <;> simp
    have hs := ih (k + 1) (some t)
    simp only [walk, List.length_append, List.length_cons]
    omega

private theorem typed_walk (n : Names) (k : Nat) (r : Schema.Clustered.Row)
    (rs : List Schema.Clustered.Row) :
    walk n k (some (embed r)) (rs.map embed) =
      Clustered.orderIssues n.owner k ((r :: rs).map Schema.Clustered.Row.key) := by
  induction rs generalizing k r with
  | nil => rfl
  | cons t ts ih =>
    rw [List.map_cons, walk, ih]
    simp only [List.map_cons]
    rw [Clustered.orderIssues]
    have hp (x : Schema.Clustered.Row) : (embed x).pair = x.key := rfl
    have hb : (embed r).b ≠ none := by simp [embed]
    have hn : nulls n k (embed t) = [] := rfl
    by_cases h : r.key < t.key <;> simp [order, hp, hb, hn, h]

theorem typed_trace (n : Names) (rows : List Schema.Clustered.Row) :
    trace n (rows.map embed) = Clustered.trace n.owner rows := by
  cases rows with
  | nil => rfl
  | cons r rs => exact typed_walk n 2 r rs

theorem agrees (b : Binding s) {ts rows} (hd : terms? b = some ts) (ht : b.rows? = some rows)
    (p : Profile) (m : Report.Budget) :
    Clustered.Diagnostic.check b p m = Clustered.check b p m := by
  rw [Clustered.Diagnostic.check, hd, Clustered.check_projected b ht, (strict_iff b hd rows).mp ht]
  simp only [typed_trace]

theorem pass_iff (b : Binding s) (p : Profile) (m : Report.Budget) :
    Clustered.Diagnostic.check b p m = .ok ⟨[], 0⟩ ↔ (terms? b).isSome ∧ Clustered.Valid b p := by
  cases hd : terms? b with
  | none => simp [Clustered.Diagnostic.check, hd]
  | some ts =>
    simp only [Option.isSome_some, true_and]
    constructor
    · intro h
      have hz : (Report.observe p m (trace b.names ts)).issues = [] := by
        simp only [Clustered.Diagnostic.check, hd, Except.ok.injEq] at h
        rw [h]
      have clean := (Report.visible_empty_iff p _ m).mp hz
      have hq : Report.project .quick (trace b.names ts) = [] :=
        (Report.project_empty ..).mpr (fun i hi => ⟨rfl, (clean i hi).2⟩)
      obtain ⟨rows, eq⟩ := (quick_empty ..).mp hq
      have ht := (strict_iff b hd rows).mpr eq
      exact (Clustered.check_pass_iff b p m).mp ((agrees b hd ht p m).symm.trans h)
    · rintro ⟨rows, ht, valid⟩
      rw [agrees b hd ht]
      exact (Clustered.check_pass_iff b p m).mpr ⟨rows, ht, valid⟩

theorem null_key (b : Binding s) {ts t} (hd : terms? b = some ts)
    (hm : t ∈ ts) (hn : t.b = none ∨ t.a = none) (p : Profile) (m : Report.Budget) :
    Clustered.check b p m = .error .projection ∧
      ∃ v, Clustered.Diagnostic.check b p m = .ok v ∧ v.issues ≠ [] := by
  have no : ¬∃ rows : List Schema.Clustered.Row, ts = rows.map embed := by
    rintro ⟨rs, rfl⟩
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hm
    simp [embed] at hn
  have stop : b.rows? = none := by
    cases h : b.rows? with
    | none => rfl
    | some rs => exact (no ⟨rs, (strict_iff b hd rs).mp h⟩).elim
  refine ⟨Clustered.projection_stop b stop p m, Report.observe p m (trace b.names ts),
    by simp [Clustered.Diagnostic.check, hd], ?_⟩
  intro he
  have clean := (Report.visible_empty_iff p _ m).mp he
  exact no ((quick_empty b.names 1 none ts).mp
    ((Report.project_empty ..).mpr (fun i hi => ⟨rfl, (clean i hi).2⟩)))

end Silmaril.Proofs.Formats.Sqlite.Integrity.Clustered.Diagnostic
