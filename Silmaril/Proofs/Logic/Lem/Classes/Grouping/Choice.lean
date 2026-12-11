module

public import Silmaril.Logic.Lem.Classes.Grouping.Source

public section
namespace Silmaril.Logic.Lem.Classes.Grouping.Proofs
open Core

variable {F : Fragment} {n : Nat}

private theorem sameTable {rs : List (Entry F)} {xs ys}
    (h : Table rs xs) (j : Table rs ys) : xs = ys := by
  induction h generalizing ys with
  | nil => cases j; rfl
  | cons _ _ _ _ ih => cases j with | cons _ _ _ h' => rw [ih h']

theorem restore_complete {a b : Goal n} {e : Evidence (origins F) a} {p : Evidence F b}
    (h : Restores e p) : restore e b = some ⟨p, h⟩ := by
  induction h with
  | need => simp [restore]
  | use r σ h τ eq hs xs ys hc ih =>
    have all := (collect_eq_some_iff _ _).mpr ih
    simp [restore, hs, r.factory.match_complete eq, all]

theorem unique {g : Goal n} {rs : List (Entry F)} {a} {p q : Evidence F g}
    (h : Choice rs a p) (j : Choice rs a q) : p = q := by
  obtain ⟨xs, hx, e, he, hp⟩ := h
  obtain ⟨ys, hy, f, hf, hq⟩ := j
  cases sameTable hx hy
  cases he.unique hf
  exact congrArg Subtype.val (Option.some.inj ((restore_complete hp).symm.trans (restore_complete hq)))

theorem table_origins {rs : List (Entry F)} {keys} (h : Table rs keys) :
    keys.map (·.factory) = rs := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ ih => exact congrArg (List.cons _) ih

private theorem marks_unique {e : Surface.ExprNode} {a b c : Ty n} (h : Marks e a b) (j : Marks e a c) :
    b = c := by
  revert c
  refine @Marks.rec n (fun e a b _ => ∀ {c}, Marks e a c → b = c)
    (fun es a bs _ => ∀ {cs}, Pieces es a cs → bs = cs) ?_ ?_ ?_ ?_ ?_ ?_ ?_ e a b h
  · intro e a ok c hc
    cases hc <;> first | rfl | contradiction
  · intro _ _ _ _ _ ih _ hc
    cases hc <;> first | contradiction | exact ih (by assumption)
  · intro _ _ _ _ _ ih _ hc
    cases hc <;> first | contradiction | exact ih (by assumption)
  · intro x y es a bs _ _ ih _ hc
    cases hc <;> first | contradiction | exact congrArg tuple (ih (by assumption))
  · intro x xs a b _ _ ih _ hc
    cases hc with
    | clear => contradiction
    | list _ items => exact congrArg Ty.list (ih x (by simp) (items x (by simp)))
  · intro _ _ _ _ ih _ hc
    cases hc with | last h => rw [ih h]
  · intro _ _ _ _ _ _ _ _ _ ih tail _ hc
    cases hc with | more x rest => rw [ih x, tail rest]

theorem observed_unique {es : List Surface.Expr} {a b c : Ty n} (h : Observed es a b)
    (j : Observed es a c) : b = c := by
  rcases h with ⟨ha, rfl⟩ | ⟨hn, ne, hb⟩ <;> rcases j with ⟨h', rfl⟩ | ⟨hn', _, hc⟩
  · rfl
  · contradiction
  · contradiction
  · cases es with
    | nil => contradiction
    | cons x xs => exact marks_unique (hb x (by simp)) (hc x (by simp))

private def width : Ty n → Nat
  | .prod .. => 2
  | .named c .. => c.arity
  | _ => 0

private theorem width_subst {m : Nat} (xs : List (Ty n)) (σ : Fin n → Ty m) :
    width ((tuple xs).subst σ) = xs.length := by
  unfold tuple
  split <;> rfl

theorem matching_arity {m : Nat} {xs : List (Ty n)} {ys : List (Ty m)} {σ : Fin n → Ty m}
    (same : (tuple xs).subst σ = tuple ys) : xs.length = ys.length := by
  rw [← width_subst xs σ, same]
  unfold tuple
  split <;> rfl

end Silmaril.Logic.Lem.Classes.Grouping.Proofs
