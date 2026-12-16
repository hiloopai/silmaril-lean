module

public import Silmaril.Logic.Separation.Thms

/-!
# Resource projections for Hoare transport

A state projection goes from the implementation to the specification.
These conditions concern the *existing* relational resource join.
The two lifting conditions fix different arguments of that relation.
-/

@[expose] public section

namespace Silmaril.Logic.Hoare.Transport

open Separation

variable (S T : Resource) (p : T.carrier → S.carrier)

/-- Every concrete join projects to an abstract join. -/
def MapsJoin : Prop :=
  ∀ {a b c}, T.join a b c → S.join (p a) (p b) (p c)

/-- Lift a split of the projection of a *given whole*. -/
def LiftsSplit : Prop :=
  ∀ {x y c}, S.join x y (p c) → ∃ a b, T.join a b c ∧ p a = x ∧ p b = y

/-- Lift an extension of the projection of a *given part*. -/
def LiftsExtension : Prop :=
  ∀ {a y z}, S.join (p a) y z → ∃ b c, T.join a b c ∧ p b = y ∧ p c = z

/-- Commutation of inverse image with separating conjunction. -/
def PreservesSep : Prop :=
  ∀ P F, p ⁻¹' S.sep P F = T.sep (p ⁻¹' P) (p ⁻¹' F)

/-- Commutation of inverse image with separating implication. -/
def PreservesWand : Prop :=
  ∀ P Q, p ⁻¹' S.wand P Q = T.wand (p ⁻¹' P) (p ⁻¹' Q)

end Silmaril.Logic.Hoare.Transport
