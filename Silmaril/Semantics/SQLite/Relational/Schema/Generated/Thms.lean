module

public import Silmaril.Semantics.SQLite.Relational.Schema.Generated.Defs
import Silmaril.Proofs.Semantics.SQLite.Relational.Schema.Generated.Reads

/-! Exact structural dependencies and conditional uniqueness of generated cells. -/

@[expose] public section

namespace Silmaril.SQLite.Relational.Resolved.Generated

open SelectWhere (Expr FunctionMeanings)

variable {α β : Type}

theorem reads_mapRef (e : Expr α) (f : α → β) :
    reads (e.mapRef f) = (reads e).map f := by
  induction e <;> simp [Expr.mapRef, reads, *]

/-- Two reference substitutions produce identical syntax exactly when
they agree on the reported reads. -/
theorem mapRef_eq_iff (e : Expr α) (f g : α → β) :
    e.mapRef f = e.mapRef g ↔ ∀ i ∈ reads e, f i = g i :=
  Proofs.SQLite.Schema.Generated.mapRef_eq_iff e f g

/-- Marking a single position changes the syntax iff it occurs. -/
theorem mem_reads_iff [DecidableEq α] (e : Expr α) (i : α) :
    i ∈ reads e ↔ e.mapRef (fun j => decide (j = i)) ≠ e.mapRef (fun _ => false) := by
  simp [mapRef_eq_iff]

/-- Agreement suffices for equality of both successful and error results. -/
theorem eval_congr (e : Expr α) (m : FunctionMeanings) (x y : α → SqlValue)
    (h : ∀ i ∈ reads e, x i = y i) : e.eval m x = e.eval m y :=
  Proofs.SQLite.Schema.Generated.eval_congr e m x y h

variable {Q : Type} {arity : Q → Nat} {step : Type → Type}
  {t : Table (language arity step)} {i : Fin t.width} {s : GeneratedStorage}
  {e : Expr (Fin t.width)}

theorem depends_iff (h : t.source i = .generated s e) (j : Fin t.width) :
    t.depends j i ↔ j ∈ reads e := by
  rw [Table.depends, h]; rfl

theorem no_self_read (wf : t.WF) (h : t.source i = .generated s e) : i ∉ reads e := by
  obtain ⟨rank, ranked⟩ := wf.ranked
  exact fun self => Nat.lt_irrefl _ ((ranked i).decreases i ((depends_iff h i).2 self))

/-- At most one solution, including across forward references and mixed
VIRTUAL/STORED chains. This makes no existence or SQLite conformance claim. -/
theorem unique (wf : t.WF) {m : FunctionMeanings} {x y : Fin t.width → SqlValue}
    (hx : Satisfies t m x) (hy : Satisfies t m y)
    (supplied : ∀ i, t.supplied i → x i = y i) : x = y :=
  Proofs.SQLite.Schema.Generated.unique wf hx hy supplied

end Silmaril.SQLite.Relational.Resolved.Generated
