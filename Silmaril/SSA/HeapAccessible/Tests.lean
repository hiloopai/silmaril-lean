module

import Silmaril.SSA.HeapAccessible.Thms

/-! Public clients for the total and partial local monads. -/

open Silmaril.SSA.HeapAccessible Silmaril.SSA.HeapLocal Silmaril.SSA.HeapSlice
open CategoryTheory Limits
variable (A : Type) [DecidableEq A] [Infinite A]

example : (monad A false).toFunctor.IsFinitelyAccessible.{0} := finitary A (SSA.Heap A) false

example : (monad A true).toFunctor.IsAccessible.{0} := accessible A (SSA.Heap A) true

example (V : Type) [SSA.Nom.Nominal A V] (b : Bool) :
    PreservesFilteredColimitsOfSize.{0, 0} (monadOver A (ValueHeap A V) b).toFunctor :=
  preservesFiltered A (ValueHeap A V) b

example (J : Type) [SmallCategory J] [IsFiltered J] (F : J ⥤ Obj A) (b : Bool) :
    PreservesColimit F (monad A b).toFunctor := preservesColimit F b

example (b : Bool) (κ : Cardinal.{0}) [Fact κ.IsRegular] :
    (monad A b).toFunctor.IsCardinalAccessible κ := accessibleAt A (SSA.Heap A) b κ
