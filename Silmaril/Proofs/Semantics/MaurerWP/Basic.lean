module

public import Silmaril.Semantics.MaurerWP.Defs

public section

namespace Silmaril.Semantics.MaurerWP.Proofs

universe u v
variable {α : Type u} {σ : Type v}
variable {m n : Model α σ} {w : List α} {s t : σ}

theorem antisymm (h : Submodel m n) (k : Submodel n m) : m = n := by
  funext a x
  cases e : m a x with
  | some y => exact (h a x y e).symm
  | none =>
    cases f : n a x with
    | none => rfl
    | some y => cases e.symm.trans (k a x y f)

theorem run_append (m : Model α σ) (p q : List α) (s : σ) :
    run m (p ++ q) s = (run m p s).bind (run m q) := by
  induction p generalizing s with
  | nil => rfl
  | cons a p ih =>
    cases h : m a s <;> simp [run, h, ih]

theorem run_mono (h : Submodel m n) (r : run m w s = some t) :
    run n w s = some t := by
  induction w generalizing s with
  | nil => exact r
  | cons a w ih =>
    cases e : m a s with
    | none => simp [run, e] at r
    | some x =>
      simp only [run, e, Option.bind_some] at r
      simpa [run, h a s x e] using ih r

theorem run_total (f : α → σ → σ) (w : List α) (s : σ) :
    run (total f) w s = some (w.foldl (fun x a => f a x) s) := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih => exact ih (f a s)

end Silmaril.Semantics.MaurerWP.Proofs
