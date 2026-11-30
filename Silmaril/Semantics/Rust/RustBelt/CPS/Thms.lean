module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Binding
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Contexts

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

end Silmaril.Semantics.Rust.RustBelt.CPS
