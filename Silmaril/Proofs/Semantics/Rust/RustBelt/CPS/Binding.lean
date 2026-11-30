module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Defs

import Lean.Elab.Tactic.Grind

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS

open Silmaril.Semantics.Rust.RustBelt.CPS

theorem closed_weaken (e : Expr) {scope larger : List String}
    (h : e.Closed scope) (includeScope : ∀ x ∈ scope, x ∈ larger) : e.Closed larger := by
  revert scope larger
  induction e using Expr.rec (motive_2 := fun es => ∀ scope larger : List String,
      Expr.areClosed scope es = true → (∀ x ∈ scope, x ∈ larger) →
        Expr.areClosed larger es = true) with
  | recursive self params body ih =>
    intro scope larger h includeScope
    simp only [Expr.Closed, Expr.isClosed] at h ⊢
    apply ih h
    intro x hx
    rcases List.mem_append.mp hx with hb | hs
    · exact List.mem_append_left _ hb
    · exact List.mem_append_right _ (includeScope x hs)
  | cons head tail ihHead ihTail =>
    rename_i scope larger h includeScope
    simp only [Expr.areClosed, Bool.and_eq_true] at h ⊢
    exact ⟨ihHead h.1 includeScope, ihTail _ _ h.2 includeScope⟩
  | nil => rfl
  | _ =>
    simp only [Expr.Closed, Expr.isClosed, Bool.and_eq_true, decide_eq_true_eq] <;> grind

theorem subst_eq_self_of_closed (e : Expr) (name : String) (replacement : Expr)
    {scope : List String} (h : e.Closed scope) (fresh : name ∉ scope) :
    e.subst name replacement = e := by
  revert scope
  induction e using Expr.rec (motive_2 := fun es => ∀ scope : List String,
      Expr.areClosed scope es = true → name ∉ scope → Expr.substEach name replacement es = es) with
  | recursive self params body ih =>
    intro scope h fresh
    by_cases bound : name ∈ Binder.names (self :: params)
    · simp [Expr.subst, bound]
    · have hf : name ∉ Binder.names (self :: params) ++ scope := by
        simp [List.mem_append, bound, fresh]
      simp [Expr.subst, bound, ih h hf]
  | cons head tail ihHead ihTail =>
    rename_i scope h fresh
    simp only [Expr.areClosed, Bool.and_eq_true] at h
    simp [Expr.substEach, ihHead h.1 fresh, ihTail _ h.2 fresh]
  | nil => rfl
  | _ =>
    simp only [Expr.Closed, Expr.isClosed, Expr.subst, Bool.and_eq_true, decide_eq_true_eq] <;> grind

theorem closed_subst (e : Expr) (name : String) (replacement : Expr) {scope : List String}
    (hr : replacement.Closed scope) (he : e.Closed (name :: scope)) :
    (e.subst name replacement).Closed scope := by
  revert scope
  induction e using Expr.rec (motive_2 := fun es => ∀ scope : List String,
      replacement.Closed scope → Expr.areClosed (name :: scope) es = true →
        Expr.areClosed scope (Expr.substEach name replacement es) = true) with
  | var x =>
    intro scope hr he
    by_cases hx : x = name
    · simpa [Expr.subst, hx] using hr
    · simpa [Expr.Closed, Expr.subst, Expr.isClosed, hx] using he
  | recursive self params body ih =>
    intro scope hr he
    simp only [Expr.subst, Expr.Closed, Expr.isClosed] at he ⊢
    by_cases bound : name ∈ Binder.names (self :: params)
    · rw [ite_eq_left bound]
      apply closed_weaken body he
      simp only [List.mem_append, List.mem_cons]
      grind
    · rw [ite_eq_right bound]
      apply ih
      · exact closed_weaken replacement hr (fun _ h => List.mem_append_right _ h)
      · apply closed_weaken body he
        simp only [List.mem_append, List.mem_cons]
        grind
  | cons head tail ihHead ihTail =>
    rename_i scope hr he
    simp only [Expr.substEach, Expr.areClosed, Bool.and_eq_true] at he ⊢
    exact ⟨ihHead hr he.1, ihTail _ hr he.2⟩
  | nil => rfl
  | _ =>
    simp only [Expr.Closed, Expr.isClosed, Expr.subst, Bool.and_eq_true] <;> grind

theorem toValue_toExpr (v : Value) : v.toExpr.toValue = some v := by
  cases v with
  | lit => rfl
  | recursive self params body closed =>
    simp [Expr.toValue, Value.toExpr]
    exact closed

theorem toExpr_of_toValue {e : Expr} {v : Value} (h : e.toValue = some v) : v.toExpr = e := by
  cases e <;> simp only [Expr.toValue] at h <;> try contradiction
  case recursive =>
    split at h
    · cases h
      rfl
    · contradiction
  case lit =>
    cases h
    rfl

theorem Value_closed (v : Value) : v.toExpr.Closed [] := by
  cases v with
  | lit => rfl
  | recursive self params body h =>
    simpa [Value.toExpr, Expr.Closed, Expr.isClosed] using h

theorem substList_isSome (binders : List Binder) (replacements : List Expr) (e : Expr) :
    (e.substList binders replacements).isSome = true ↔ binders.length = replacements.length := by
  induction binders generalizing replacements with
  | nil => cases replacements <;> simp [Expr.substList]
  | cons binder binders ih => cases replacements <;> simp [Expr.substList, ih]

theorem closed_substList {e result : Expr} {binders : List Binder}
    {replacements : List Expr} {scope : List String}
    (he : e.Closed (Binder.names binders ++ scope))
    (hr : ∀ replacement ∈ replacements, replacement.Closed [])
    (hs : e.substList binders replacements = some result) : result.Closed scope := by
  induction binders generalizing replacements result scope with
  | nil =>
    cases replacements with
    | nil =>
      cases hs
      exact he
    | cons => contradiction
  | cons binder binders ih =>
    cases replacements with
    | nil => contradiction
    | cons replacement replacements =>
      change (e.substList binders replacements).map
        (Expr.substBinder binder replacement) = some result at hs
      cases hTail : e.substList binders replacements with
      | none => simp [hTail] at hs
      | some intermediate =>
        have hTailClosed (localScope : List String)
            (h : e.Closed (Binder.names binders ++ localScope)) :
            intermediate.Closed localScope :=
          ih h (fun r hm => hr r (List.mem_cons_of_mem _ hm)) hTail
        simp only [hTail, Option.map_some, Option.some.injEq] at hs
        subst result
        cases binder with
        | anon => exact hTailClosed scope he
        | named name =>
          apply closed_subst
          · exact closed_weaken replacement (hr replacement (by simp)) (by simp)
          · apply hTailClosed (name :: scope)
            apply closed_weaken e he
            simp only [Binder.names, List.filterMap_cons, Binder.name?, List.cons_append,
              List.mem_cons, List.mem_append]
            grind

theorem closed_of_toValue {e : Expr} (h : e.toValue.isSome = true) : e.Closed [] := by
  cases hv : e.toValue with
  | none => simp [hv] at h
  | some v => rw [← toExpr_of_toValue hv]; exact Value_closed v

private theorem closed_branch {scope : List String} {branches : List Expr} {index : Nat}
    {branch : Expr} (hc : Expr.areClosed scope branches = true)
    (hb : branches[index]? = some branch) : branch.Closed scope := by
  induction branches generalizing index with
  | nil => simp at hb
  | cons head tail ih =>
    simp only [Expr.areClosed, Bool.and_eq_true] at hc
    cases index with
    | zero => simpa using (show head = branch from Option.some.inj hb) ▸ hc.1
    | succ index => exact ih hc.2 (by simpa using hb)

theorem controlStep_preserves_closed {e result : Expr}
    (step : ControlStep e result) (closed : e.Closed []) : result.Closed [] := by
  cases step with
  | beta args callee instantiated =>
    apply closed_substList (by simpa using callee) ?_ instantiated
    intro replacement hm
    rcases List.mem_cons.mp hm with rfl | hm
    · simpa [Expr.Closed, Expr.isClosed] using callee
    · exact closed_of_toValue (args _ hm)
  | case nonnegative lookup =>
    exact closed_branch (by simpa [Expr.Closed, Expr.isClosed] using closed) lookup

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS
