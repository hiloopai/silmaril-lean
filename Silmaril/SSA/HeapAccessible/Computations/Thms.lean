module

public import Silmaril.SSA.HeapAccessible.Support.Thms
public import Silmaril.SSA.HeapLocal.Monad.Thms

import Silmaril.Proofs.SSA.HeapAccessible.Computations

@[expose] public section

namespace Silmaril.SSA.HeapAccessible

open _root_.SSA _root_.SSA.Nom HeapSlice CategoryTheory Limits
open HeapLocal
variable {A H J : Type} [DecidableEq A] [Infinite A] [NomSepAlg A H] [Store A H]
  [SmallCategory J] [IsFiltered J] (F : J ⥤ Family A H) (b : Bool)

/-- Each local computation returns at most one value, lifted with its exact footprint. -/
theorem computation_lifts (t : T b (apex F)) :
    ∃ (i : J) (u : T b (F.obj i)), HeapLocal.map b (leg F i) u = t :=
  Proofs.computation_lifts F b t

theorem computation_eq_lifts (i : J) (u v : T b (F.obj i))
    (e : HeapLocal.map b (leg F i) u = HeapLocal.map b (leg F i) v) :
    ∃ (j : J) (f : i ⟶ j), HeapLocal.map b (F.map f) u = HeapLocal.map b (F.map f) v :=
  Proofs.computation_eq_lifts F b i u v e

/-- The image of the explicit slice colimit is again a colimit. -/
noncomputable def mappedColimit : IsColimit ((monadOver A H b).toFunctor.mapCocone (sliceCocone F)) :=
  filteredColimit _ _ (computation_lifts F b) (computation_eq_lifts F b)

theorem preservesColimit : PreservesColimit F (monadOver A H b).toFunctor :=
  preservesColimit_of_preserves_colimit_cocone (sliceColimit F) (mappedColimit F b)

end Silmaril.SSA.HeapAccessible
