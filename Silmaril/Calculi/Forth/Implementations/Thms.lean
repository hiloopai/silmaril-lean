module

public import Silmaril.Calculi.Forth.Implementations.Defs
import Silmaril.Proofs.Calculi.Forth.Implementations

/-! # The information order and the limit of resource-bounded evaluation -/

@[expose] public section

namespace Silmaril.Calculi.Forth

namespace Implementation

variable {X Y : Type} {S : Spec X Y} {i j : Implementation S} {x : X} {y : Y}

/-- Order by inclusion of the graph of answers. Determinism makes union
single-valued, so binary join and meet both have executable implementations. -/
instance : DistribLattice (Implementation S) where
  le i j := j.Extends i
  le_refl _ _ _ h := h
  le_trans _ _ _ f g x y h := g x y (f x y h)
  le_antisymm _ _ h g := by exact Proofs.antisymm h g
  sup := join
  inf := meet
  le_sup_left _ _ _ _ h := by exact Proofs.joinSome.mpr (.inl h)
  le_sup_right _ _ _ _ h := by exact Proofs.joinSome.mpr (.inr h)
  sup_le _ _ _ f g x y h := by exact (Proofs.joinSome.mp h).elim (f x y) (g x y)
  inf_le_left _ _ _ _ h := by exact (Proofs.meetSome.mp h).1
  inf_le_right _ _ _ _ h := by exact (Proofs.meetSome.mp h).2
  le_inf _ _ _ f g x y h := by exact Proofs.meetSome.mpr ⟨f x y h, g x y h⟩
  le_sup_inf _ _ _ := by exact Proofs.distrib

instance : OrderBot (Implementation S) where
  bot := refuse S
  bot_le _ _ _ h := by cases h

noncomputable instance : OrderTop (Implementation S) where
  top := full S
  le_top i _ _ h := by exact Proofs.fullSome.mpr (i.sound h)

theorem le_iff : i ≤ j ↔ ∀ x y, i.run x = some y → j.run x = some y := Iff.rfl

@[simp] theorem bot_run : (⊥ : Implementation S).run x = none := rfl

theorem sup_run : (i ⊔ j).run x = some y ↔ i.run x = some y ∨ j.run x = some y :=
  Proofs.joinSome

theorem inf_run : (i ⊓ j).run x = some y ↔ i.run x = some y ∧ j.run x = some y :=
  Proofs.meetSome

theorem top_run : (⊤ : Implementation S).run x = some y ↔ S.accepts x y :=
  Proofs.fullSome

theorem EventuallyComplete.isLUB {f : Nat → Implementation S} (h : EventuallyComplete f) :
    IsLUB (Set.range f) ⊤ :=
  ⟨fun _ _ => le_top, fun _ g => Proofs.leastUpper f h (fun n => g ⟨n, rfl⟩)⟩

end Implementation

namespace Machine

variable {A N P : Type} (M : Machine A N P)

theorem approx_run (n : Nat) (c : State A N P) (s : List A) :
    (M.approx n).run c = some s ↔ M.run n c = some (.ok s) :=
  Proofs.approxSome M n c s

theorem approx_zero : M.approx 0 = ⊥ := rfl

theorem approx_monotone : Monotone M.approx := by
  intro n m h c s hs
  exact (M.approx_run m c s).mpr (run_stable ((M.approx_run n c s).mp hs) h)

theorem approx_complete : Implementation.EventuallyComplete M.approx := by
  intro c s h
  obtain ⟨n, hn⟩ := Eval.eventually h
  exact ⟨n, fun m hm => (M.approx_run m c s).mpr (hn m hm)⟩

/-- Pointwise eventual completeness gives the least upper bound without
claiming a uniform sufficient budget or a decision procedure for termination. -/
theorem approx_isLUB : IsLUB (Set.range M.approx) ⊤ :=
  M.approx_complete.isLUB

end Machine
end Silmaril.Calculi.Forth
