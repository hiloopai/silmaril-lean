module

public import Silmaril.SSA.SequentialFoundations.Iteration.Thms
public import Silmaril.SSA.SequentialFoundations.Algebras.Thms
public import Silmaril.SSA.SequentialFoundations.Syntax.Thms
public import Silmaril.SSA.SequentialFoundations.Separation.Thms
public import Silmaril.SSA.Krishnaswami.Cat.FreydEquiv.Thms

/-!
# Sequential foundations of Neel Krishnaswami's SSA calculi

Use the native iteration operator on a loop from either indexed calculus
or from the syntactic model. For the statement index and boundaries see
docs/ssa/ssa-v2/comparisons/foundations.md.
-/

@[expose] public section

namespace SSA.SequentialFoundations

open CategoryTheory MonoidalCategory Limits

universe u v w
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
  (K : IndexedElgotFreyd.{w} V) {Γ A B : V}

local notation "F" => K.toElgotFreyd
local notation "J" => includePure K.toElgotFreyd.toFreyd

/-- An indexed body returns either a result or a new state. The corresponding
ordinary body carries Γ on feedback and changes to the native coproduct. -/
noncomputable def feedback (g : K.Hom (Γ ⊗ A) (B ⊕ₒ A)) :
    (J).obj (Γ ⊗ A) ⟶ (J).obj B ⨿ (J).obj (Γ ⊗ A) :=
  (show (J).obj (Γ ⊗ A) ⟶ (J).obj (B ⊕ₒ (Γ ⊗ A)) from (F).hat g) ≫
    (sumIso (F).toFreyd B (Γ ⊗ A)).hom

theorem iterate_feedback (g : K.Hom (Γ ⊗ A) (B ⊕ₒ A)) :
    (nativeIteration F).iterate (feedback K g) = K.iter g :=
  (iterate_chosen F (X := (J).obj (Γ ⊗ A)) (Y := (J).obj B) ((F).hat g)).trans
    (K.toElgotFreyd_toIndexed_iter g)

end SSA.SequentialFoundations
