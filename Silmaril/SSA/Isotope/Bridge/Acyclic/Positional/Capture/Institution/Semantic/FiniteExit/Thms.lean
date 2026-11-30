module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Positional.Capture.Institution.Semantic.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Positional.Capture.Institution.Readback.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.Positional.Capture.Institution.Semantic.FiniteExit

/-! # Ranked and finite-exit institutions modulo coherent-model satisfaction -/

@[expose] public section

namespace Silmaril.Isotope.Institution.Acyclic.Captured

open CategoryTheory CategoryTheory.Limits
open Silmaril.SSA.LambdaRTL.Quotient (semSetoid quotFunctor)

universe u v w x y h k

variable {τ : Type u} {ε : Type w} [TypeFormers τ]
  {P : InstrSig.WithUniverses.{u, v, w} τ ε}
  {V : Type x} {C : Type y} [Category.{h} V] [Category.{k} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] {J : V ⥤ C} [StrongElgotFreydCategory J]
  [FreydCategory.CentralUnit J]

/-- Lowering then reading back retains the truth of the ordered-exit equation
in every coherent model. -/
theorem ranked_finiteExit_roundTrip_semantic (e : RankedEquation P) :
    (semSetoid (rankedRoom J P)).r (readbackFiniteExit (rankedFiniteExit e)) e :=
  fun K => (sat_readbackFiniteExit K (rankedFiniteExit e)).trans (sat_rankedFiniteExit K e)

/-- Reading back then lowering retains the truth of the original native
equation, including direct branches. -/
theorem finiteExit_ranked_roundTrip_semantic (e : FiniteExitEquation P) :
    (semSetoid (finiteExitRoom J P)).r (rankedFiniteExit (readbackFiniteExit e)) e :=
  fun K => (sat_rankedFiniteExit K (readbackFiniteExit e)).trans (sat_readbackFiniteExit K e)

theorem ranked_finiteExit_quot (P : InstrSig.WithUniverses.{u, v, w} τ ε) :
    quotFunctor.map (rankedFiniteExitCorridor J P) ≫ quotFunctor.map (finiteExitRankedCorridor J P) =
      𝟙 (quotFunctor.obj (rankedRoom J P)) :=
  ranked_finiteExit_quot_proof P ranked_finiteExit_roundTrip_semantic

theorem finiteExit_ranked_quot (P : InstrSig.WithUniverses.{u, v, w} τ ε) :
    quotFunctor.map (finiteExitRankedCorridor J P) ≫ quotFunctor.map (rankedFiniteExitCorridor J P) =
      𝟙 (quotFunctor.obj (finiteExitRoom J P)) :=
  finiteExit_ranked_quot_proof P finiteExit_ranked_roundTrip_semantic

/-- The existing lowering and readback induce inverse natural corridors on
satisfaction classes over the full type-former-preserving signature category. -/
noncomputable def rankedFiniteExitSemanticNaturalIso (J : V ⥤ C) [StrongElgotFreydCategory J]
    [FreydCategory.CentralUnit J] :
    (rankedSemanticInstitution.{u, v, w} J).I ≅ (finiteExitSemanticInstitution.{u, v, w} J).I :=
  NatIso.ofComponents (fun (P : TypeSignature.WithUniverses.{u, v, w}) =>
    ⟨quotFunctor.map (rankedFiniteExitCorridor J P.prim),
      quotFunctor.map (finiteExitRankedCorridor J P.prim),
      ranked_finiteExit_quot P.prim, finiteExit_ranked_quot P.prim⟩)
    (fun f => (Functor.whiskerRight (rankedFiniteExitNatural J) quotFunctor).naturality f)

end Silmaril.Isotope.Institution.Acyclic.Captured
