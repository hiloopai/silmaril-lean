module

public import Silmaril.Semantics.SQLite.Relational.Schema.Generated.Defs

public section

namespace Silmaril.Proofs.SQLite.Schema.Generated

open Silmaril.SQLite.Relational
open Silmaril.SQLite.Relational.Resolved
open Silmaril.SQLite.Relational.Resolved.Generated
open SelectWhere (Expr FunctionMeanings)

variable {α β : Type}

theorem mapRef_eq_iff (e : Expr α) (f g : α → β) :
    e.mapRef f = e.mapRef g ↔ ∀ i ∈ reads e, f i = g i := by
  induction e <;> simp [Expr.mapRef, reads, -List.mem_append, List.forall_mem_append, *]

theorem eval_congr (e : Expr α) (m : FunctionMeanings) (x y : α → SqlValue)
    (h : ∀ i ∈ reads e, x i = y i) : e.eval m x = e.eval m y := by
  have he := (mapRef_eq_iff e x y).2 h
  simpa only [Expr.eval_mapRef, Function.id_comp] using congrArg (Expr.eval m id) he

theorem unique {Q : Type} {arity : Q → Nat} {step : Type → Type}
    {t : Table (language arity step)} (wf : t.WF) {m : FunctionMeanings}
    {x y : Fin t.width → SqlValue} (hx : Satisfies t m x) (hy : Satisfies t m y)
    (supplied : ∀ i, t.supplied i → x i = y i) : x = y := by
  funext i
  refine wf.wellFounded.induction (C := fun j => x j = y j) i ?_
  intro j ih
  cases hs : t.source j with
  | supplied d => exact supplied j (by simp [Table.supplied, hs, Source.generation])
  | generated s e =>
    have he := eval_congr e m x y (by simpa [Table.depends, hs, Source.dependencies, language] using ih)
    have cell : cell? t m j e x = cell? t m j e y := by unfold cell?; rw [he]
    exact Option.some.inj ((hx j s e hs).symm.trans (cell.trans (hy j s e hs)))

end Silmaril.Proofs.SQLite.Schema.Generated
