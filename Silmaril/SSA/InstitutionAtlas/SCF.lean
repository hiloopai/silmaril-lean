module

public import Silmaril.SSA.IndexedLambdaSSA.SCF.Validation

/-!
# Changing the spelling of an MLIR loop lowering

Client of the region view of `scf.while` and Ghalayini and Krishnaswami's
λSSA and LetIter. The equations and inequalities here compare sets of
observations, including faults and divergence.
-/

@[expose] public section

namespace Silmaril.SSA.InstitutionAtlas.Loops

open IndexedLambdaSSA
open MLIR.SCF.LetIter (RegionLoop)
open Isotope.Institution.Observational (Model iterBeh)
open CategoryTheory

universe u v w

variable {Φ : Type u} {n : Nat} (loop : RegionLoop Φ n)

/-- A front end has wrapped the result of the whole loop in a one-field tuple. -/
def boxed : Iter .unaryBinary Empty Φ n :=
  .tuple .unary (fun _ => Iter.quote .unaryBinary loop.lower)

theorem different_spelling : boxed loop ≠ Iter.quote .unaryBinary loop.lower := by
  intro h
  cases h

theorem same_class :
    (Iter.presentation .unaryBinary).classOf (boxed loop) =
      (Iter.presentation .unaryBinary).classOf (Iter.quote .unaryBinary loop.lower) :=
  ((Iter.presentation .unaryBinary).classOf_eq_iff _ _).mpr rfl

theorem accepted [DecidableEq Φ] : SCF.validateIter loop (boxed loop) = true :=
  (SCF.validateIter_iff _ _).mpr (Iter.expand_quote .unaryBinary loop.lower)

theorem all_observations [DecidableEq Φ] (M : Model.{u,v,w} Φ n) :
    iterBeh M (boxed loop).expand = loop.observe M :=
  SCF.validateIter_sound loop _ (accepted loop) M

/-- The comparison via any LetIter spelling agrees with the direct
single-exit comparison as an isomorphism of institutions. -/
theorem via_iter (p q : Profile) :
    SCF.iterIso.{u,v,w} Φ p ≪≫ Observations.singleExitIso p Φ q = SCF.ssaIso Φ q := by
  unfold SCF.iterIso SCF.ssaIso Observations.singleExitIso
  erw [Iso.trans_assoc, Iso.symm_self_id_assoc]

end Silmaril.SSA.InstitutionAtlas.Loops
