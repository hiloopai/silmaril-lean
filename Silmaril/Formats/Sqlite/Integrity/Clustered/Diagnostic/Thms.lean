module
public import Silmaril.Formats.Sqlite.Integrity.Clustered.Diagnostic.Defs
public import Silmaril.Formats.Sqlite.Integrity.Clustered.Thms
import Silmaril.Proofs.Formats.Sqlite.Integrity.Clustered.Diagnostic

public section
namespace Silmaril.Formats.Sqlite.Integrity.Clustered.Diagnostic
open Schema.Clustered (Names Binding)
open BTree.Wire.Tree (Entry Limits)

variable {file : Bytes} {limits : Limits} {s : WholeImage.Snapshot file limits}

theorem record_iff (e : Entry) (t : Terms) :
    record? e = some t ↔ ∃ raw xs, e = .indexRecord raw ∧ raw.head? = some 4 ∧
      Record.decode? .utf8 (Bytes.ofList raw) = some xs ∧ xs.toList = t.physical :=
  Proofs.Formats.Sqlite.Integrity.Clustered.Diagnostic.record_iff ..

theorem terms_iff (b : Binding s) (ts : List Terms) :
    terms? b = some ts ↔
      List.Forall₂ (fun e t => record? e = some t) b.tree.assembly.entries ts :=
  List.mapM_eq_some_iff_forall₂

/-- Comparison operands come from exactly the declared primary slots. -/
theorem raw_pair (t : Terms) :
    (Schema.Clustered.projection.primaryKeyTuple? t.physical).bind entryOf = some t.pair := by
  rcases t with ⟨b, a, v⟩
  cases b <;> cases a <;> rfl

theorem scalar_order (i j : Int64) :
    scalar none < scalar (some i) ∧ ¬scalar (some i) < scalar none ∧
      (scalar (some i) < scalar (some j) ↔ i.toInt < j.toInt) := by simp [scalar]

theorem pair_lt (x y : Terms) :
    x.pair < y.pair ↔ scalar x.b < scalar y.b ∨
      (scalar x.b = scalar y.b ∧ scalar x.a < scalar y.a) := by
  simp [Terms.pair, List.cons_lt_cons_iff]

theorem order_iff (n : Names) (k : Nat) (t u : Terms) :
    order n k (some t) u = [.primaryOrder n.owner k] ↔ t.b ≠ none ∧ ¬t.pair < u.pair := by
  simp [order]

/-- Split at any ordinal. The immediate predecessor is retained, even
across a page boundary or after an error. The first row has no predecessor. -/
theorem phases (n : Names) (xs : List Terms) (t : Terms) (ys : List Terms) :
    trace n (xs ++ t :: ys) = trace n xs ++ order n (1 + xs.length) xs.getLast? t ++
      nulls n (1 + xs.length) t ++ walk n (1 + xs.length + 1) (some t) ys := by
  unfold trace
  rw [Proofs.Formats.Sqlite.Integrity.Clustered.Diagnostic.split, walk]
  simp [List.append_assoc]

theorem quick_step (n : Names) (k : Nat) (prev : Option Terms) (t : Terms) (ts : List Terms) :
    Report.project .quick (walk n k prev (t :: ts)) =
      nulls n k t ++ Report.project .quick (walk n (k + 1) (some t) ts) :=
  Proofs.Formats.Sqlite.Integrity.Clustered.Diagnostic.quick_step ..

theorem trace_bound (b : Binding s) {ts : List Terms} (hd : terms? b = some ts) :
    (trace b.names ts).length ≤ 3 * b.tree.assembly.entries.length := by
  rw [((terms_iff b ts).mp hd).length_eq]
  exact Proofs.Formats.Sqlite.Integrity.Clustered.Diagnostic.bound ..

/-- The strict projection succeeds exactly on embeddings of typed rows. -/
theorem strict_iff (b : Binding s) {ts : List Terms} (hd : terms? b = some ts)
    (rows : List Schema.Clustered.Row) : b.rows? = some rows ↔ ts = rows.map embed :=
  Proofs.Formats.Sqlite.Integrity.Clustered.Diagnostic.strict_iff b hd rows

theorem agrees (b : Binding s) {ts rows} (hd : terms? b = some ts) (ht : b.rows? = some rows)
    (p : Profile) (m : Report.Budget) : check b p m = Clustered.check b p m :=
  Proofs.Formats.Sqlite.Integrity.Clustered.Diagnostic.agrees b hd ht p m

/-- An empty diagnostic observation never enlarges strict validity. -/
theorem pass_iff (b : Binding s) (p : Profile) (m : Report.Budget) :
    check b p m = .ok ⟨[], 0⟩ ↔ (terms? b).isSome ∧ Clustered.Valid b p :=
  Proofs.Formats.Sqlite.Integrity.Clustered.Diagnostic.pass_iff b p m

/-- A missing key term always stops the strict checker and leaves at
least one diagnostic visible. A finite full prefix may show order first. -/
theorem null_key (b : Binding s) {ts t} (hd : terms? b = some ts)
    (hm : t ∈ ts) (hn : t.b = none ∨ t.a = none) (p : Profile) (m : Report.Budget) :
    Clustered.check b p m = .error .projection ∧
      ∃ v, check b p m = .ok v ∧ v.issues ≠ [] :=
  Proofs.Formats.Sqlite.Integrity.Clustered.Diagnostic.null_key b hd hm hn p m

theorem projection_stop (b : Binding s) (hd : terms? b = none) (p : Profile) (m : Report.Budget) :
    check b p m = .error .projection := by simp [check, hd]

theorem recover (b : Binding s) (p : Profile) (m : Report.Budget) :
    check b p m = (check b .full .unlimited).map (fun v => Report.observe p m v.issues) := by
  unfold check
  cases terms? b <;> rfl

theorem limited_eq_cap (b : Binding s) (p : Profile) (n : Nat) :
    check b p (.limited n) =
      (check b p .unlimited).map (Report.View.cap (Report.effective n)) := by
  unfold check
  cases terms? b <;> rfl

theorem unlimited_refines (b : Binding s) {p : Profile} {v : Report.View}
    (h : check b p .unlimited = .ok v) (n : Nat) :
    ∃ w, check b p (.limited n) = .ok w ∧ v.Refines w := by
  rw [limited_eq_cap, h]
  exact ⟨_, rfl, rfl, List.take_prefix _ _⟩

theorem recap (b : Binding s) (p : Profile) {m n : Nat} (h : Report.effective m ≤ Report.effective n) :
    (check b p (.limited n)).map (Report.View.cap (Report.effective m)) = check b p (.limited m) := by
  unfold check
  cases terms? b <;> simp [Except.map, Report.recap p _ h]

/-- Equal full prefixes and totals can mask different quick diagnostics. -/
theorem limited_full_loses_column :
    let n : Schema.Clustered.Names := ⟨"t", "a", "v", "b"⟩
    let r : Terms := ⟨some 0, some 0, none⟩
    let a := trace n [r, ⟨some 0, none, none⟩]
    let b := trace n [r, ⟨none, some 1, none⟩]
    Report.observe .full (.limited 1) a = Report.observe .full (.limited 1) b ∧
      Report.observe .quick (.limited 1) a ≠ Report.observe .quick (.limited 1) b := by decide

end Silmaril.Formats.Sqlite.Integrity.Clustered.Diagnostic
