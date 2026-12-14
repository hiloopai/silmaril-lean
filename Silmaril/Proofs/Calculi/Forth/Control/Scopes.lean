module

public import Silmaril.Proofs.Calculi.Forth.Control.Calculus

/-! # Framed subprograms and local bindings -/

@[expose] public section
namespace Silmaril.Calculi.Forth.Control.Proofs

open Silmaril.Isotope (Value)
open Silmaril.Isotope.LambdaSSA.Semantics (Env)

variable {α Φ W B : Type} {rel : Spec α Φ W} {input : Env α} {instr : Instr α Φ W}
  {p q : Program α Φ} {xs : List (Cell α)} {s : W} {P : Post α W}
  {vs : List (Value α)} {x : Value α}

abbrev Relation (α W B : Type) := List (Value α) → W → B → W → Prop

/-- A framed computation pushes one result above its original frame
and an untouched caller stack. Quantifying over continuations composes
these specifications without assuming determinism. -/
def Framed (rel : Spec α Φ W) (p : Program α Φ) (put : B → Cell α) (R : Relation α W B) :=
  ∀ vs xs s P, May rel p (.frame vs :: xs) s P ↔
    ∃ z t, R vs s z t ∧ P (put z :: .frame vs :: xs) t

variable {put : B → Cell α} {R S : Relation α W B} (H : Exact rel input instr)
include H

theorem bind_one (hp : Framed rel p put R) :
    May rel (scope .bind p) (.val x :: .frame vs :: xs) s P ↔
      ∃ z t, R (x :: vs) s z t ∧ P (put z :: .frame vs :: xs) t := by
  unfold Framed at hp
  simp only [scope, seq, stack H, Stack.apply, Option.some.injEq, exists_eq_left', hp]

theorem bind_pair (hp : Framed rel p put R) :
    May rel (scope .bindPair p) (.val x :: .frame vs :: xs) s P ↔
      ∃ a b, x = .pair a b ∧ ∃ z t, R (b :: a :: vs) s z t ∧ P (put z :: .frame vs :: xs) t := by
  unfold Framed at hp
  cases x <;> simp [scope, seq, stack H, Stack.apply, hp, and_assoc, exists_and_left]

theorem cases_sum (hp : Framed rel p put R) (hq : Framed rel q put S) :
    May rel (scope .split (choose p q)) (.val x :: .frame vs :: xs) s P ↔
      (∃ a, x = .inl a ∧ ∃ z t, R (a :: vs) s z t ∧ P (put z :: .frame vs :: xs) t) ∨
      (∃ b, x = .inr b ∧ ∃ z t, S (b :: vs) s z t ∧ P (put z :: .frame vs :: xs) t) := by
  unfold Framed at hp hq
  cases x <;> simp [scope, seq, stack H, Stack.apply, branch, hp, hq]

theorem opening (hp : Framed rel p put R) :
    May rel (openCode p) xs s P ↔ ∃ z t, R [] s z t ∧ P (put z :: xs) t := by
  unfold Framed at hp
  simp only [openCode, seq, literal, hp, stack H, Stack.apply, Option.some.injEq, exists_eq_left']

end Silmaril.Calculi.Forth.Control.Proofs
