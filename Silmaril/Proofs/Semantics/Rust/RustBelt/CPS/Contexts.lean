module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Binding

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS

open Silmaril.Semantics.Rust.RustBelt.CPS

private theorem toExpr_inj {v w : Value} : v.toExpr = w.toExpr ↔ v = w := by
  constructor
  · intro h
    simpa only [toValue_toExpr, Option.some.injEq] using congrArg Expr.toValue h
  · rintro rfl
    rfl

private theorem toExpr_ne_of_none {e : Expr} (h : e.toValue = none) (v : Value) :
    v.toExpr ≠ e := by
  rintro rfl
  simp [toValue_toExpr] at h

private theorem app_args_unique {vs ws : List Value} {e d : Expr} {es ds : List Expr}
    (he : e.toValue = none) (hd : d.toValue = none)
    (h : vs.map Value.toExpr ++ e :: es = ws.map Value.toExpr ++ d :: ds) :
    vs = ws ∧ e = d ∧ es = ds := by
  induction vs generalizing ws with
  | nil =>
    cases ws with
    | nil => simpa using h
    | cons w ws =>
      have eq := (List.cons.inj h).1
      simp [eq, toValue_toExpr] at he
  | cons v vs ih =>
    cases ws with
    | nil =>
      have eq := (List.cons.inj h).1
      simp [← eq, toValue_toExpr] at hd
    | cons w ws =>
      have ⟨heads, tails⟩ := List.cons.inj h
      obtain ⟨values, holes, rest⟩ := ih tails
      exact ⟨by rw [toExpr_inj.mp heads, values], holes, rest⟩

theorem fillItem_injective (frame : ContextItem) {e d : Expr}
    (h : frame.fill e = frame.fill d) : e = d := by
  cases frame <;> simpa [ContextItem.fill] using h

/-- A non-value hole fixes the next operand of the surrounding expression. -/
theorem fillItem_noValue_injective {left right : ContextItem} {e d : Expr}
    (he : e.toValue = none) (hd : d.toValue = none)
    (h : left.fill e = right.fill d) : left = right := by
  cases left <;> cases right <;>
    simp_all [ContextItem.fill, toExpr_inj, toValue_toExpr, toExpr_ne_of_none]
  case appR.appR =>
    obtain ⟨values, _, rest⟩ := app_args_unique he hd h.2
    exact ⟨values, rest⟩

theorem fillItem_toValue (frame : ContextItem) (e : Expr) : (frame.fill e).toValue = none := by
  cases frame <;> rfl

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS
