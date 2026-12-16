module

public import Silmaril.SSA.IndexedLambdaSSA.SCF.Defs
import Silmaril.Proofs.SSA.IndexedLambdaSSA.SCF

/-!
# The SCF loop region view, LetIter and single-exit λSSA

Inverses hold on observational classes. The SCF initializer itself may be
an arbitrary positional LetIter program. This does not describe all MLIR.
-/

@[expose] public section

namespace Silmaril.SSA.IndexedLambdaSSA.SCF

open Silmaril.Isotope
open Silmaril.Isotope.Institution.Observational
open Silmaril.Isotope.Morphism
open Silmaril.MLIR.SCF.LetIter (RegionLoop)
open LetIter.LocallyNameless (Tm)

universe u v w

variable {Φ : Type u} {n : Nat}

open CategoryTheory Silmaril.Logic.Institution

theorem wrap_observe (M : Model.{u,v,w} Φ n) (a : Tm Empty Φ n) :
    (wrap a).observe M = iterBeh M a :=
  Silmaril.Proofs.SSA.IndexedLambdaSSA.SCF.wrap_observe M a

theorem lower_obs_iff (a b : RegionLoop Φ n) :
    (SSAIter.termSetoid.{u,v,w} Φ n).r a.lower b.lower ↔ (loopSetoid.{u,v,w} Φ n).r a b := by
  change Tm.Obs _ _ ↔ ∀ M : Model.{u,v,w} Φ n, a.observe M = b.observe M
  refine (iter_obs_iff _ _).trans (((letIter Φ).obsEq_iff _ _).trans ?_)
  simp only [RegionLoop.observe_eq_iterBeh, letIter]

theorem lower_wrap (a : Tm Empty Φ n) : (SSAIter.termSetoid.{u,v,w} Φ n).r (wrap a).lower a :=
  (iter_obs_iff _ _).mpr (((letIter Φ).obsEq_iff _ _).mpr fun M =>
    RegionLoop.observe_eq_iterBeh.symm.trans (wrap_observe M a))

theorem wrap_lower (r : RegionLoop Φ n) : (loopSetoid.{u,v,w} Φ n).r (wrap r.lower) r :=
  fun M => (wrap_observe M r.lower).trans RegionLoop.observe_eq_iterBeh.symm

def programs : Quotient (loopSetoid.{u,v,w} Φ n) ≃ Quotient (SSAIter.termSetoid.{u,v,w} Φ n) where
  toFun := Quotient.map RegionLoop.lower (fun a b h => (lower_obs_iff a b).mpr h)
  invFun := Quotient.map wrap (fun a b h M =>
    (wrap_observe M a).trans ((iterBeh_eq_of_obs h M).trans (wrap_observe M b).symm))
  left_inv q := Quotient.inductionOn q fun r => Quotient.sound (wrap_lower r)
  right_inv q := Quotient.inductionOn q fun a => Quotient.sound (lower_wrap a)

theorem lower_beh (M : Model.{u,v,w} Φ n) (a : (loops.{u,v,w} Φ).Prog n) :
    (letIterQ Φ).beh M (programs a) = (loops Φ).beh M a :=
  Quotient.inductionOn a fun _ => RegionLoop.observe_eq_iterBeh.symm

variable (Φ)

def lowerIso : Iso (C := CoIns) (loops.{u,v,w} Φ).inst (letIterQ.{u,v,w} Φ).inst :=
  IndexedProducts.coInsIso (Discrete.natIso fun n =>
    IndexedProducts.roomIso (Observations.sentenceEquiv (programs (n := n.as))) (Iso.refl _)
      (fun M s => by
        cases s with
        | eq a b => exact iff_of_eq (congrArg₂ Eq (lower_beh M.as a) (lower_beh M.as b))
        | le a b => exact iff_of_eq (congrArg₂ (· ⊆ ·) (lower_beh M.as a) (lower_beh M.as b))))

def iterIso (p : Profile) :
    Iso (C := CoIns) (loops.{u,v,w} Φ).inst (Observations.termsQ.{u,v,w} p Φ).inst :=
  lowerIso Φ ≪≫ (Observations.termsQIso p Φ).symm

def ssaIso (p : Profile) :
    Iso (C := CoIns) (loops.{u,v,w} Φ).inst (Observations.regionsQ.{u,v,w} p Φ).inst :=
  lowerIso Φ ≪≫ iterSSAIso Φ ≪≫ (Observations.regionsQIso p Φ).symm

end Silmaril.SSA.IndexedLambdaSSA.SCF
