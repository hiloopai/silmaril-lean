module

import Silmaril.Wasm.Wax.Full.Decompile.Sections.Declarations.Defs

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.Declarations

/-! The same ordered pair of traversals occurs during checking, collection and resolution. -/

variable {α β γ δ : Type} {M : Type → Type} [Monad M] [LawfulMonad M]
  {xs : List α} {ys : List β} {a : α → γ} {b : β → γ}

theorem loops (u : δ → α → δ) (v : δ → β → δ) (z : δ) (f : γ → δ → M (ForInStep δ))
    (ha : ∀ x ∈ xs, ∀ s, f (a x) s = pure (.yield (u s x)))
    (hb : ∀ y ∈ ys, ∀ s, f (b y) s = pure (.yield (v s y))) :
    forIn (xs.map a ++ ys.map b) z f = pure (ys.foldl v (xs.foldl u z)) := by
  induction xs generalizing z with
  | nil =>
    simp only [List.map_nil, List.nil_append, List.foldl_nil]
    induction ys generalizing z with
    | nil => rfl
    | cons y ys ih =>
      simp only [List.map_cons, List.forIn_cons, hb y (by simp), pure_bind, List.foldl_cons]
      exact ih (fun t ht => hb t (by simp [ht])) _
  | cons x xs ih =>
    simp only [List.map_cons, List.cons_append, List.forIn_cons, ha x (by simp), pure_bind, List.foldl_cons]
    exact ih _ (fun t ht => ha t (by simp [ht]))

theorem skip (z : δ) (f : γ → δ → M (ForInStep δ))
    (ha : ∀ x ∈ xs, ∀ s, f (a x) s = pure (.yield s))
    (hb : ∀ y ∈ ys, ∀ s, f (b y) s = pure (.yield s)) :
    forIn (xs.map a ++ ys.map b) z f = pure z := by
  rw [loops (fun s _ => s) (fun s _ => s) _ _ ha hb]; simp

theorem emptyMap (xs : List α) : xs.flatMap (fun _ => ([] : List β)) = [] := by
  induction xs <;> simp_all

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.Declarations
