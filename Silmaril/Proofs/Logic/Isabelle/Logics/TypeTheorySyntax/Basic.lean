module

public import Silmaril.Logic.Isabelle.Logics.TypeTheorySyntax.Defs

public section

namespace Silmaril.Proofs.Logic.Isabelle.Logics.TypeTheorySyntax

open Silmaril.Logic.Isabelle.Logics Quote

private theorem unary_inj (n m s t : Nat) (h : unary n s = unary m t) :
    n = m ∧ s = t := by
  induction n generalizing m with
  | zero => cases m <;> simp only [unary] at h <;> omega
  | succ n ih =>
    cases m with
    | zero => simp only [unary] at h; omega
    | succ m =>
      simp only [unary] at h
      obtain ⟨rfl, rfl⟩ := ih m (by omega)
      exact ⟨rfl, rfl⟩

theorem pack_inj (x y : Quote) (s t : Nat) (h : pack x s = pack y t) :
    x = y ∧ s = t := by
  induction x generalizing y s t with
  | atom n =>
    cases y with
    | fork => simp only [pack] at h; omega
    | atom m =>
      simp only [pack] at h
      obtain ⟨rfl, rfl⟩ := unary_inj n m s t (by omega)
      exact ⟨rfl, rfl⟩
  | fork a b ia ib =>
    cases y with
    | atom => simp only [pack] at h; omega
    | fork c d =>
      simp only [pack] at h
      obtain ⟨rfl, e⟩ := ia c (pack b s) (pack d t) (by omega)
      obtain ⟨rfl, rfl⟩ := ib d s t e
      exact ⟨rfl, rfl⟩

theorem list_inj {α : Type} {q : α → Quote} (hq : Function.Injective q) :
    Function.Injective (list q) := by
  intro xs
  induction xs with
  | nil => intro ys h; cases ys <;> simp_all [list]
  | cons x xs ih =>
    intro ys h
    cases ys with
    | nil => cases h
    | cons y ys =>
      obtain ⟨e, f⟩ := Quote.fork.inj h
      rw [hq e, ih f]

end Silmaril.Proofs.Logic.Isabelle.Logics.TypeTheorySyntax
