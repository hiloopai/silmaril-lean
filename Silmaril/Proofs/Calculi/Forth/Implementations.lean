module

public import Silmaril.Calculi.Forth.Implementations.Defs

public section

namespace Silmaril.Calculi.Forth.Proofs

open Implementation

variable {X Y : Type} {S : Spec X Y} {i j k : Implementation S} {x : X} {y : Y}

theorem antisymm (h : j.Extends i) (g : i.Extends j) : i = j := by
  cases i; cases j; congr
  funext x
  exact Option.ext fun y => ⟨h x y, g x y⟩

theorem joinSome : (join i j).run x = some y ↔ i.run x = some y ∨ j.run x = some y := by
  cases hi : i.run x with
  | none => simp [join, hi]
  | some z =>
    simp [join, hi]
    exact fun hj => S.unique (i.sound hi) (j.sound hj)

theorem meetSome : (meet i j).run x = some y ↔ i.run x = some y ∧ j.run x = some y := by
  cases hi : i.run x with
  | none => simp [meet, hi]
  | some z =>
    simp [meet, hi]
    exact fun hj => S.unique (i.sound hi) (j.sound hj)

theorem distrib : (join i (meet j k)).Extends (meet (join i j) (join i k)) := by
  intro x y h
  simp only [meetSome, joinSome] at h ⊢
  exact or_and_left.mpr h

theorem fullSome : (full S).run x = some y ↔ S.accepts x y := by
  refine ⟨(full S).sound, fun hy => ?_⟩
  have e : ∃ z, S.accepts x z := ⟨y, hy⟩
  simp only [full, dite_eq_left e, S.unique e.choose_spec hy]

theorem leastUpper (f : Nat → Implementation S) (h : EventuallyComplete f)
    (g : ∀ n, i.Extends (f n)) : i.Extends (full S) := by
  intro x y e
  obtain ⟨n, hn⟩ := h x y ((full S).sound e)
  exact g n x y (hn n (le_refl n))

variable {A N P : Type} (M : Machine A N P)

theorem approxSome (n : Nat) (c : State A N P) (s : List A) :
    (M.approx n).run c = some s ↔ M.run n c = some (.ok s) := by
  change (M.run n c).bind Except.toOption = some s ↔ _
  cases M.run n c with
  | none => simp
  | some r => cases r <;> simp [Except.toOption]

end Silmaril.Calculi.Forth.Proofs
