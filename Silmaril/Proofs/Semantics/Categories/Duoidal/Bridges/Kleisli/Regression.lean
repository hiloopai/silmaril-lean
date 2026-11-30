module

import Silmaril.Semantics.Categories.Duoidal.Bridges.Freyd.Thms
import Silmaril.Semantics.Categories.Duoidal.Bridges.Kleisli.Thms
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Control.Monad.Writer

/-! # A strictly lax ordered Kleisli tensor

Sequence adds counts and parallel takes their maximum. Comparison preserves
the returned value and puts greater counts lower in the order. -/

namespace Silmaril.Elgot.OrderedKleisli.Regression

open CategoryTheory
open CategoryTheory.FreydCategory.OrderedParallel
open scoped MonoidalCategory Silmaril.Elgot.OrderedKleisli

private abbrev Counted := Writer (Multiplicative Nat)

private instance resultOrder (A : Type) : Preorder (Counted A) where
  le x y := x.run.1 = y.run.1 ∧ y.run.2.toAdd ≤ x.run.2.toAdd
  le_refl _ := ⟨rfl, le_rfl⟩
  le_trans _ _ _ h k := ⟨h.1.trans k.1, k.2.trans h.2⟩

private def pairing : ParallelPairing Counted where
  pair x y := WriterT.mk ((x.run.1, y.run.1), Multiplicative.ofAdd
    (max x.run.2.toAdd y.run.2.toAdd))
  natural _ _ _ _ := rfl
  swap x y := WriterT.ext _ _ (by
    change (_, Multiplicative.ofAdd (max x.run.2.toAdd y.run.2.toAdd)) =
      (_, Multiplicative.ofAdd (max y.run.2.toAdd x.run.2.toAdd))
    rw [Nat.max_comm]
    rfl)
  assoc x y z := WriterT.ext _ _ (by
    change (_, Multiplicative.ofAdd (max (max x.run.2.toAdd y.run.2.toAdd) z.run.2.toAdd)) =
      (_, Multiplicative.ofAdd (max x.run.2.toAdd (max y.run.2.toAdd z.run.2.toAdd)))
    rw [Nat.max_assoc]
    rfl)
  rightUnit x := WriterT.ext _ _ (by
    change (x.run.1, Multiplicative.ofAdd (max x.run.2.toAdd 0)) = x.run
    rw [Nat.max_zero]
    rfl)

private theorem bind_mono : BindMonotone (m := Counted) := by
  intro A B x y f g hx hk
  have h := hk x.run.1
  change x.run.1 = y.run.1 ∧ _ at hx
  change (f x.run.1).run.1 = (g y.run.1).run.1 ∧
    y.run.2.toAdd + (g y.run.1).run.2.toAdd ≤ x.run.2.toAdd + (f x.run.1).run.2.toAdd
  rw [← hx.1]
  exact ⟨h.1, Nat.add_le_add hx.2 h.2⟩

private theorem pair_mono : PairMonotone pairing := by
  intro A B x x' y y' hx hy
  exact ⟨Prod.ext hx.1 hy.1, max_le (hx.2.trans (le_max_left _ _))
    (hy.2.trans (le_max_right _ _))⟩

private theorem exchange : BindExchange pairing := by
  intro A B C D x y f g
  change _ ∧ max (x.run.2.toAdd + (f x.run.1).run.2.toAdd)
    (y.run.2.toAdd + (g y.run.1).run.2.toAdd) ≤
      max x.run.2.toAdd y.run.2.toAdd + max (f x.run.1).run.2.toAdd (g y.run.1).run.2.toAdd
  exact ⟨rfl, max_le (Nat.add_le_add (le_max_left _ _) (le_max_left _ _))
    (Nat.add_le_add (le_max_right _ _) (le_max_right _ _))⟩

local notation "J" => Kleisli.Adjunction.toKleisli (ofTypeMonad Counted)

private noncomputable def parallel : FreydCategory.OrderedParallel J := ofParallelPairing pairing pair_mono exchange

private def tick : (J).obj PUnit ⟶ (J).obj PUnit :=
  ⟨TypeCat.ofHom fun _ => (MonadWriter.tell (Multiplicative.ofAdd 1) : Counted PUnit)⟩

example {X Y Z : Kleisli (ofTypeMonad Counted)}
    {f f' : X ⟶ Y} {g g' : Y ⟶ Z} (hf : f ≤ f') (hg : g ≤ g') :
    f ≫ g ≤ f' ≫ g' := comp_mono bind_mono hf hg

example : ((parallel.par tick tick).of PUnit.unit).run =
    ((PUnit.unit, PUnit.unit), Multiplicative.ofAdd 1) := by
  rw [parallel, par_apply]
  rfl

/-- Both schedules are admitted, and the left schedule's count strictly
exceeds the parallel count. Thus this ordered tensor fails exact exchange. -/
theorem strict_schedule :
    leftSchedule tick tick ≤ parallel.tensor tick tick ∧
      rightSchedule tick tick ≤ parallel.tensor tick tick ∧
      ¬ parallel.tensor tick tick ≤ leftSchedule tick tick := by
  obtain ⟨hl, hr⟩ := schedules_le parallel tick tick
  refine ⟨hl, hr, ?_⟩
  intro h
  rw [parallel, ofParallelPairing_tensor] at h
  have impossible : 2 ≤ (1 : Nat) := (h (PUnit.unit, PUnit.unit)).2
  exact (by decide : ¬ (2 ≤ (1 : Nat))) impossible

theorem not_exact : ¬ ExactExchange parallel := by
  intro h
  exact strict_schedule.2.2 ((exact_iff_schedules.mp h tick tick).1.symm.le)

end Silmaril.Elgot.OrderedKleisli.Regression
