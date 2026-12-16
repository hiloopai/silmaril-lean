module

public import Silmaril.SSA.HeapLocal.Complete.Defs
import Silmaril.Proofs.SSA.HeapLocal.Complete

/-!
# The partial local heap monad is complete Elgot

New answer to the iteration question in Neel Krishnaswami's
`notes/heap-monad.md` §6. The guard allows every loop.
-/

@[expose] public section

namespace Silmaril.SSA.HeapLocal

open HeapSlice CategoryTheory Calco2019
variable (A : Type) [DecidableEq A] [Infinite A]

theorem dagger_fix {X Y : KleisliObj A true} (f : X ⟶ (kSums A).sum Y X) :
    f ≫ (kSums A).desc (𝟙 Y) (dagger f) = dagger f := Proofs.dagger_fix f

noncomputable def fixpoints : (Guardedness.greatest (kSums A)).Fixpoints where
  iterate f _ := dagger f
  fixpoint f _ := dagger_fix A f

theorem naturalCodiagonal : (fixpoints A).NaturalCodiagonal where
  naturality f g _ _ := Proofs.dagger_natural f g
  codiagonal f _ _ _ _ := Proofs.dagger_codiagonal f

theorem uniformity : (fixpoints A).Uniform (Kleisli.Adjunction.toKleisli (monad A true)) :=
  fun f g u _ _ h => Proofs.dagger_uniform f g u h

/-- The library derives dinaturality from the other laws for total guardedness. -/
noncomputable def completeElgot : GuardedElgotMonad (sums A) where
  monad := monad A true
  guard := .greatest _
  iteration := ⟨fixpoints A, naturalCodiagonal A,
    dinaturality_of_uniform (fixpoints A) (naturalCodiagonal A) (uniformity A)⟩
  uniformity := uniformity A

theorem completeElgot_total : (completeElgot A).IsElgot := fun _ => trivial

theorem completeElgot_iter {X Y : KleisliObj A true} (f : X ⟶ (kSums A).sum Y X) :
    arrow ((completeElgot A).iteration.iterate f trivial) = iter (arrow f) := rfl

end Silmaril.SSA.HeapLocal
