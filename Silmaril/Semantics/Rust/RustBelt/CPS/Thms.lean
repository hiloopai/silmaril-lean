module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Binding
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Contexts
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.HeadStep
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.ContextStep
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Resolved

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS

theorem closed_weaken (e : Expr) {scope larger : List String}
    (h : e.Closed scope) (includeScope : ∀ x ∈ scope, x ∈ larger) : e.Closed larger :=
  Proofs.Semantics.Rust.RustBelt.CPS.closed_weaken e h includeScope

/-- Substitution for a name outside the scope of a closed expression leaves it fixed.
In particular, any substitution fixes the expression of a value. -/
theorem subst_eq_self_of_closed (e : Expr) (name : String) (replacement : Expr)
    {scope : List String} (h : e.Closed scope) (fresh : name ∉ scope) :
    e.subst name replacement = e :=
  Proofs.Semantics.Rust.RustBelt.CPS.subst_eq_self_of_closed e name replacement h fresh

theorem closed_subst (e : Expr) (name : String) (replacement : Expr) {scope : List String}
    (hr : replacement.Closed scope) (he : e.Closed (name :: scope)) :
    (e.subst name replacement).Closed scope :=
  Proofs.Semantics.Rust.RustBelt.CPS.closed_subst e name replacement hr he

@[simp] theorem toValue_toExpr (v : Value) : v.toExpr.toValue = some v :=
  Proofs.Semantics.Rust.RustBelt.CPS.toValue_toExpr v

theorem toExpr_of_toValue {e : Expr} {v : Value} (h : e.toValue = some v) : v.toExpr = e :=
  Proofs.Semantics.Rust.RustBelt.CPS.toExpr_of_toValue h

theorem Value.closed (v : Value) : v.toExpr.Closed [] :=
  Proofs.Semantics.Rust.RustBelt.CPS.Value_closed v

theorem closed_of_toValue {e : Expr} (h : e.toValue.isSome = true) : e.Closed [] :=
  Proofs.Semantics.Rust.RustBelt.CPS.closed_of_toValue h

theorem substList_isSome (binders : List Binder) (replacements : List Expr) (e : Expr) :
    (e.substList binders replacements).isSome = true ↔ binders.length = replacements.length :=
  Proofs.Semantics.Rust.RustBelt.CPS.substList_isSome binders replacements e

/-- Installing closed replacements discharges the scope contributed by the binder list. -/
theorem closed_substList {e result : Expr} {binders : List Binder}
    {replacements : List Expr} {scope : List String}
    (he : e.Closed (Binder.names binders ++ scope))
    (hr : ∀ replacement ∈ replacements, replacement.Closed [])
    (hs : e.substList binders replacements = some result) : result.Closed scope :=
  Proofs.Semantics.Rust.RustBelt.CPS.closed_substList he hr hs

theorem controlStep_preserves_closed {e result : Expr}
    (step : ControlStep e result) (closed : e.Closed []) : result.Closed [] :=
  Proofs.Semantics.Rust.RustBelt.CPS.controlStep_preserves_closed step closed

theorem fillItem_injective (frame : ContextItem) {e d : Expr}
    (h : frame.fill e = frame.fill d) : e = d :=
  Proofs.Semantics.Rust.RustBelt.CPS.fillItem_injective frame h

/-- The artifact's `fill_item_no_val_inj` (pinned `lang.v` lines 397–408). -/
theorem fillItem_noValue_injective {left right : ContextItem} {e d : Expr}
    (he : e.toValue = none) (hd : d.toValue = none)
    (h : left.fill e = right.fill d) : left = right :=
  Proofs.Semantics.Rust.RustBelt.CPS.fillItem_noValue_injective he hd h

@[simp] theorem fillItem_toValue (frame : ContextItem) (e : Expr) : (frame.fill e).toValue = none :=
  Proofs.Semantics.Rust.RustBelt.CPS.fillItem_toValue frame e

/-- This is the closure invariant for all cells, including recursive payloads. -/
theorem heap_value_closed {heap : Heap} {l : Operational.Location} {cell : Cell}
    (_lookup : heap l = some cell) : cell.value.toExpr.Closed [] :=
  cell.value.closed

/-- Any positive allocation can choose a fresh block of a finite heap. -/
theorem alloc_fresh {heap : Heap} {size : Int} (finite : heap.Finite) (positive : 0 < size) :
    ∃ l, HeadStep (.alloc (.lit (.int size))) heap (.lit (.loc l)) (heap.initMem l size) [] :=
  Proofs.Semantics.Rust.RustBelt.CPS.alloc_fresh finite positive

theorem headStep_preserves_finite {e result : Expr} {heap next : Heap} {children : List Expr}
    (step : HeadStep e heap result next children) (finite : heap.Finite) : next.Finite :=
  Proofs.Semantics.Rust.RustBelt.CPS.headStep_preserves_finite step finite

theorem headStep_preserves_closed {e result : Expr} {heap next : Heap} {children : List Expr}
    (step : HeadStep e heap result next children) (closed : e.Closed []) :
    result.Closed [] ∧ Expr.areClosed [] children = true :=
  Proofs.Semantics.Rust.RustBelt.CPS.headStep_preserves_closed step closed

theorem headStep_not_value {e result : Expr} {heap next : Heap} {children : List Expr}
    (step : HeadStep e heap result next children) : e.toValue = none :=
  Proofs.Semantics.Rust.RustBelt.CPS.headStep_not_value step

/-- The artifact's `head_ctx_step_val`. A head step at a filled frame requires a value in its hole. -/
theorem headStep_fillItem_value {frame : ContextItem} {e result : Expr}
    {heap next : Heap} {children : List Expr}
    (step : HeadStep (frame.fill e) heap result next children) : e.toValue.isSome = true :=
  Proofs.Semantics.Rust.RustBelt.CPS.headStep_fillItem_value step

theorem stuck_not_headStep {heap next : Heap} {result : Expr} {children : List Expr} :
    ¬HeadStep Expr.stuck heap result next children :=
  Proofs.Semantics.Rust.RustBelt.CPS.stuck_not_headStep

theorem contextStep_preserves {e result : Expr} {heap next : Heap} {children : List Expr}
    (step : ContextStep e heap result next children) (closed : e.Closed []) (finite : heap.Finite) :
    result.Closed [] ∧ Expr.areClosed [] children = true ∧ next.Finite :=
  Proofs.Semantics.Rust.RustBelt.CPS.contextStep_preserves step closed finite

theorem contextStep_fill (outer : Context) {e result : Expr} {heap next : Heap}
    {children : List Expr} (step : ContextStep e heap result next children) :
    ContextStep (outer.fill e) heap (outer.fill result) next children :=
  Proofs.Semantics.Rust.RustBelt.CPS.contextStep_fill outer step

/-- The embeddings preserve and reflect every resolved head step. Reflection gives an
embedded result, heap and list of fork children for every CPS step on embedded inputs. -/
theorem resolved_headStep_iff {e : Operational.Expr} {heap : Operational.Heap}
    {result : Expr} {next : Heap} {children : List Expr} :
    HeadStep (ofResolved e) (Heap.ofResolved heap) result next children ↔
      ∃ r h cs, Operational.HeadStep e heap r h cs ∧
        result = ofResolved r ∧ next = Heap.ofResolved h ∧ children = cs.map ofResolved :=
  Proofs.Semantics.Rust.RustBelt.CPS.resolved_headStep_iff

end Silmaril.Semantics.Rust.RustBelt.CPS
