module

public import Silmaril.SSA.QuotientIteration.NameLoss.Defs
import Silmaril.Proofs.SSA.QuotientIteration.NameLoss

/-! # Safe open-pool classes violate general uniformity -/

@[expose] public section

namespace Silmaril.SSA.QuotientIteration.NameLoss

open _root_.SSA Nom PoolBisim Pool.PoolTraces.Uniformity
open scoped Pool.PoolTraces.Uniformity

theorem source_safe (z : State) : Safe machine sem (source z) := Proofs.source_safe z

theorem target_safe (n : ℕ) : Safe machine sem (target n) := Proofs.target_safe n

noncomputable def g : Arrow machine sem State (Unit ⊕ State) :=
  Arrow.ofTree source source_adm source_safe

noncomputable def f : Arrow machine sem ℕ (Unit ⊕ ℕ) :=
  Arrow.ofTree target target_adm target_safe

/-- Equality of pool classes at every input, including all frames and
both infinite observations. -/
theorem commutes (z : State) :
    f.run (forgetKey z) = (Arrow.seq hyp g (Arrow.rename forgetKey forget_adm)).run z :=
  Proofs.commutes (Lift.ofTree ..) (Lift.ofTree ..) z

/-- Only the linked loop can diverge at this entry in the still environment. -/
theorem separates : (Arrow.dagger hyp f).run 0 ≠ (Arrow.dagger hyp g).run (0, 0) :=
  Proofs.separates (Lift.ofTree ..) (Lift.ofTree ..)

theorem no_uniformity :
    ¬ ∀ (a : Arrow machine sem ℕ (Unit ⊕ ℕ)) (b : Arrow machine sem State (Unit ⊕ State)),
      (∀ z, a.run (forgetKey z) = (Arrow.seq hyp b (Arrow.rename forgetKey forget_adm)).run z) →
      ∀ z, (Arrow.dagger hyp a).run (forgetKey z) = (Arrow.dagger hyp b).run z :=
  fun h => separates (h f g commutes (0, 0))

/-- No complete Elgot model can admit these two rounds, identify the
two paths around this square and recover both observed loop classes.
The output observation map need not be injective. -/
theorem no_elgot.{v} {N : ElgotMonad.{0, 0, v} ℤ}
    {a : ℕ → N.T (Unit ⊕ ℕ)} {b : State → N.T (Unit ⊕ State)}
    (ha : N.Adm a) (hb : N.Adm b)
    (sq : ∀ z, a (forgetKey z) =
      N.bind (b z) (Sum.elim (fun y => N.ret (.inl y)) (fun x => N.ret (.inr (forgetKey x))))) :
    ¬ ∃ obs : N.T Unit → PoolClass machine sem Unit,
      obs (N.dagger a 0) = (Arrow.dagger hyp f).run 0 ∧
      obs (N.dagger b (0, 0)) = (Arrow.dagger hyp g).run (0, 0) := by
  rintro ⟨obs, h₁, h₂⟩
  exact separates (h₁.symm.trans ((congrArg obs (N.dagger_unif ha hb forget_adm sq (0, 0))).trans h₂))

/-- The map from G4 to pool classes is defined and surjective here.
It identifies distinct resumptions already at the projected round type. -/
theorem resToPool_not_injective :
    ¬ Function.Injective (resToPool (X := Unit ⊕ ℕ) w1 persistent equivariant noInvent equivSem localEnabled) :=
  Proofs.resToPool_not_injective (f := f) (g := g) (Lift.ofTree ..) (Lift.ofTree ..)

end Silmaril.SSA.QuotientIteration.NameLoss
