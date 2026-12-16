module

public import Silmaril.SSA.HeapLocal.FreeFunctor.Defs

import Silmaril.Proofs.SSA.HeapLocal.FreeFunctor

@[expose] public section

namespace Silmaril.SSA.HeapLocal.Algebra

open _root_.SSA HeapSlice CategoryTheory
variable {A H : Type} [DecidableEq A] [Infinite A] [NomSepAlg A H] [Store A H] {b : Bool}
  {X Y Z W : Alg A H b} {U V : Family A H}

variable (b) (D : Family A H)

theorem joinFree_left (f : Hom U V) :
    both (freeMap b f) (𝟙 (Free b D)) ≫ joinFree b V D =
      joinFree b U D ≫ freeMap b (tensorMap f (Hom.id D)) :=
  Proofs.joinFree_left b D f

theorem joinFree_right (f : Hom U V) :
    both (𝟙 (Free b D)) (freeMap b f) ≫ joinFree b D V =
      joinFree b D U ≫ freeMap b (tensorMap (Hom.id D) f) :=
  Proofs.joinFree_right b D f

theorem joinFree_assoc (U V : Family A H) :
    both (joinFree b U V) (𝟙 (Free b D)) ≫ joinFree b (tensor U V) D ≫ freeMap b (reassoc U V D) =
      associate (Free b U) (Free b V) (Free b D) ≫ both (𝟙 (Free b U)) (joinFree b V D) ≫
        joinFree b U (tensor V D) :=
  Proofs.joinFree_assoc b D U V

theorem joinFree_leftUnit :
    (leftUnit (Free b D)).hom = both (𝟙 (one A H b)) (𝟙 (Free b D)) ≫
      joinFree b (HeapSlice.unit A H) D ≫ freeMap b (dropLeft D) :=
  Proofs.joinFree_leftUnit b D

theorem joinFree_rightUnit :
    (rightUnit (Free b D)).hom = both (𝟙 (Free b D)) (𝟙 (one A H b)) ≫
      joinFree b D (HeapSlice.unit A H) ≫ freeMap b (dropRight D) :=
  Proofs.joinFree_rightUnit b D

theorem joinFree_swap (U V : Family A H) :
    joinFree b U V ≫ freeMap b (swap U V) = exchange (Free b U) (Free b V) ≫ joinFree b V U :=
  Proofs.joinFree_swap b U V

/-- With a pure first argument the comparison recovers separating strength. -/
theorem joinFree_strength (U V : Family A H) :
    image (box (seeds b U) (full (Free b V))) (joinFree b U V) = strength b U V :=
  Proofs.joinFree_strength b U V

/-- On two free computations the comparison is the original Fubini map. -/
theorem joinFree_parallel (U V : Family A H) :
    restrict (joinFree b U V) = parallel b U V :=
  Proofs.joinFree_parallel b U V

variable (A H)

attribute [local instance] monoidal symmetric

/-- The comparison is invertible and respects both units and reassociation. -/
noncomputable def freeCore : (free A H b).CoreMonoidal where
  εIso := Iso.refl _
  μIso := freeTensor b
  μIso_hom_natural_left f X' := joinFree_left b X' f
  μIso_hom_natural_right X' f := joinFree_right b X' f
  associativity X Y Z := joinFree_assoc b Z X Y
  left_unitality := joinFree_leftUnit b
  right_unitality := joinFree_rightUnit b

/-- The free functor is strong symmetric monoidal for the separating tensors. -/
@[instance_reducible] noncomputable def freeBraided : (free A H b).Braided where
  toMonoidal := (freeCore A H b).toMonoidal
  braided := joinFree_swap b

end Silmaril.SSA.HeapLocal.Algebra
