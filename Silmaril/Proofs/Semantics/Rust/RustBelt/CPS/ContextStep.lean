module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.HeadStep

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS

open Silmaril.Semantics.Rust.RustBelt.CPS

private theorem areClosed_append (scope : List String) (xs ys : List Expr) :
    Expr.areClosed scope (xs ++ ys) = (Expr.areClosed scope xs && Expr.areClosed scope ys) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [Expr.areClosed, ih, Bool.and_assoc]

/-- Plugging a closed term leaves exactly the closure requirements on the frame's other operands. -/
private theorem fillItem_closed_iff (frame : ContextItem) {e d : Expr} {scope : List String}
    (hd : d.Closed scope) :
    (frame.fill e).Closed scope ↔ e.Closed scope ∧ (frame.fill d).Closed scope := by
  cases frame <;> simp [ContextItem.fill, Expr.Closed, Expr.isClosed, areClosed_append,
    Expr.areClosed, show d.isClosed scope = true from hd, and_assoc, and_left_comm, and_comm]

private theorem closed_fill (context : Context) {e : Expr} {scope : List String}
    (h : (context.fill e).Closed scope) :
    e.Closed scope ∧ ∀ d, d.Closed scope → (context.fill d).Closed scope := by
  induction context generalizing e with
  | nil => exact ⟨h, fun _ hd => hd⟩
  | cons frame rest ih =>
    change (Context.fill rest (frame.fill e)).Closed scope at h
    obtain ⟨closed, replace⟩ := ih h
    refine ⟨((fillItem_closed_iff frame (d := .lit .poison) rfl).mp closed).1, ?_⟩
    intro d hd
    exact replace _ ((fillItem_closed_iff frame hd).mp closed).2

theorem contextStep_preserves {e result : Expr} {heap next : Heap} {children : List Expr}
    (step : ContextStep e heap result next children) (closed : e.Closed []) (finite : heap.Finite) :
    result.Closed [] ∧ Expr.areClosed [] children = true ∧ next.Finite := by
  cases step with
  | fill context step =>
    obtain ⟨holeClosed, replace⟩ := closed_fill context closed
    obtain ⟨resultClosed, childrenClosed⟩ := headStep_preserves_closed step holeClosed
    exact ⟨replace _ resultClosed, childrenClosed, headStep_preserves_finite step finite⟩

theorem contextStep_fill (outer : Context) {e result : Expr} {heap next : Heap}
    {children : List Expr} (step : ContextStep e heap result next children) :
    ContextStep (outer.fill e) heap (outer.fill result) next children := by
  cases step with
  | fill inner head =>
    simpa only [Context.fill, List.foldl_append] using ContextStep.fill (inner ++ outer) head

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS
