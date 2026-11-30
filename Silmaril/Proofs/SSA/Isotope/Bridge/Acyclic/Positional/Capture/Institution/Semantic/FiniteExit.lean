module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Positional.Capture.Institution.Semantic.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Positional.Capture.Institution.Readback.Thms

public section

namespace Silmaril.Isotope.Institution.Acyclic.Captured

open CategoryTheory CategoryTheory.Limits
open Silmaril.Logic.Institution (Room)
open Silmaril.SSA.LambdaRTL.Quotient (semSetoid quotFunctor)

universe u v w x y h k

variable {τ : Type u} {ε : Type w} [TypeFormers τ]
  {V : Type x} {C : Type y} [Category.{h} V] [Category.{k} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] {J : V ⥤ C} [StrongElgotFreydCategory J]
  [FreydCategory.CentralUnit J]

set_option backward.isDefEq.respectTransparency false in
theorem ranked_finiteExit_quot_proof (P : InstrSig.WithUniverses.{u, v, w} τ ε)
    (roundTrip : ∀ e, (semSetoid (rankedRoom J P)).r (readbackFiniteExit (rankedFiniteExit e)) e) :
    quotFunctor.map (rankedFiniteExitCorridor J P) ≫ quotFunctor.map (finiteExitRankedCorridor J P) =
      𝟙 (quotFunctor.obj (rankedRoom J P)) := by
  apply Room.hom_ext
  · funext q
    induction q using Quotient.ind with
    | _ e => exact Quotient.sound (roundTrip e)
  · rfl

set_option backward.isDefEq.respectTransparency false in
theorem finiteExit_ranked_quot_proof (P : InstrSig.WithUniverses.{u, v, w} τ ε)
    (roundTrip : ∀ e, (semSetoid (finiteExitRoom J P)).r (rankedFiniteExit (readbackFiniteExit e)) e) :
    quotFunctor.map (finiteExitRankedCorridor J P) ≫ quotFunctor.map (rankedFiniteExitCorridor J P) =
      𝟙 (quotFunctor.obj (finiteExitRoom J P)) := by
  apply Room.hom_ext
  · funext q
    induction q using Quotient.ind with
    | _ e => exact Quotient.sound (roundTrip e)
  · rfl

end Silmaril.Isotope.Institution.Acyclic.Captured
