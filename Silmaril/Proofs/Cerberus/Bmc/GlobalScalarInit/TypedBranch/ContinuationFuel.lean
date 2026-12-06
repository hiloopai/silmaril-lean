module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.Order.Defs

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation

open Core CoreAdapter

private def Preserves {α : Type} (x y : Option α) : Prop := ∀ a, x = some a → y = some a

private theorem same {α : Type} (x : Option α) : Preserves x x := fun _ h => h

private theorem bindPreserves {α β : Type} {x y : Option α} {f g : α → Option β}
    (h : Preserves x y) (k : ∀ a, Preserves (f a) (g a)) : Preserves (x.bind f) (y.bind g) := by
  intro b hb
  obtain ⟨a,ha,hb⟩ := Option.bind_eq_some_iff.mp hb
  exact Option.bind_eq_some_iff.mpr ⟨a,h a ha,k a b hb⟩

private theorem mapPreserves {α β : Type} (xs : List α) {f g : α → Option β}
    (h : ∀ a, Preserves (f a) (g a)) : Preserves (xs.mapM f) (xs.mapM g) := by
  induction xs with
  | nil => exact same _
  | cons x xs ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind]
    exact bindPreserves (h x) (fun _ => bindPreserves ih (fun _ => same _))

private theorem evalSucc (s : Scope) (n : Nat) : ∀ p body,
    Preserves (eval s n p body) (eval s (n+1) p body) := by
  induction n with
  | zero => intro p body e h; simp [eval] at h
  | succ n ih =>
    intro p body
    rcases body with ⟨ann,node⟩
    cases node <;> simp only [eval, Option.bind_eq_bind]
    all_goals
      repeat first
        | exact same _
        | exact ih _ _
        | apply bindPreserves
        | apply mapPreserves
        | intro a

private theorem resolveSucc (s : Scope) (n : Nat) : ∀ p body,
    Preserves (Order.resolve s n p body) (Order.resolve s (n+1) p body) := by
  induction n with
  | zero => intro p body t h; simp [Order.resolve] at h
  | succ n ih =>
    intro p body
    rcases body with ⟨ann,node⟩
    cases node <;> simp only [Order.resolve, Option.bind_eq_bind]
    all_goals
      repeat first
        | exact same _
        | exact ih _ _
        | apply bindPreserves
        | apply mapPreserves
        | intro a

-- The two induction proofs use the same lifting rules but neither evaluator
-- is defined in terms of the other.
theorem evalFuelProof (s : Scope) (p : Path) (body : Body) {n m : Nat} (le : n ≤ m) (e : Eval)
    (h : eval s n p body = some e) : eval s m p body = some e := by
  induction le with
  | refl => exact h
  | step _ ih => exact evalSucc s _ p body e ih

theorem resolveFuelProof (s : Scope) (p : Path) (body : Body) {n m : Nat} (le : n ≤ m) (t : Order.Tree)
    (h : Order.resolve s n p body = some t) : Order.resolve s m p body = some t := by
  induction le with
  | refl => exact h
  | step _ ih => exact resolveSucc s _ p body t ih

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation
