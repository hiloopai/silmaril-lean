module

public import Silmaril.SSA.ResumptionModel.Bound.Thms

/-!
# Systems of named segment observations

New bounded version of the coalgebra in Neel Krishnaswami's *ssa-v2*, (G4).
Positions, dead observations and the bound may depend on the test.
-/

@[expose] public section

namespace Silmaril.SSA.ResumptionModel

open _root_.SSA _root_.SSA.Nom
universe u

/-- A small family of tests, with an index type for successful ends at each test. -/
structure Profile (𝔸 : Type u) where
  I : Type u
  P : I → Type u
  L : I → Type u
  K : I → Type u
  [positions : ∀ i, Nominal 𝔸 (P i)]
  [dead : ∀ i, Nominal 𝔸 (L i)]

attribute [instance] Profile.positions Profile.dead

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] (D : Profile 𝔸)
  (Fml X : Type u) [Nominal 𝔸 Fml] [Nominal 𝔸 X]

abbrev View (Y : Type u) [Nominal 𝔸 Y] :=
  ∀ i : D.I, Seg.NObs 𝔸 (D.P i) (D.L i) (Head 𝔸 Fml X Y)

variable {D Fml X} {Y Z T : Type u} [Nominal 𝔸 Y] [Nominal 𝔸 Z] [Nominal 𝔸 T]

def View.map (f : Arrow 𝔸 Y Z) (o : View D Fml X Y) : View D Fml X Z :=
  fun i => mapObs (Head.map f) (o i)

theorem View.map_comp (f : Arrow 𝔸 Y Z) (g : Arrow 𝔸 Z T) (o : View D Fml X Y) :
    o.map (g.comp f) = (o.map f).map g := by
  unfold View.map
  rw [show Head.map (g.comp f) = (Head.map g).comp (Head.map f) from MulActionHom.ext (Head.map_comp f g)]
  exact funext fun _ => mapObs_comp _ _ _

theorem View.map_id (o : View D Fml X Y) : o.map (MulActionHom.id _) = o := by
  unfold View.map
  rw [show Head.map (MulActionHom.id _) = MulActionHom.id _ from MulActionHom.ext Head.map_id]
  exact funext fun _ => mapObs_id _

variable (D Fml X)

/-- Restrictions on the observations at all renamings of a state.
This allows both admissibility of each segment and equivariance of a transition. -/
structure Rule where
  holds : {Y : Type u} → [Nominal 𝔸 Y] → (FinPerm 𝔸 → View D Fml X Y) → Prop
  image : ∀ {Y Z : Type u} [Nominal 𝔸 Y] [Nominal 𝔸 Z] (f : Arrow 𝔸 Y Z)
    (o : FinPerm 𝔸 → View D Fml X Y), holds o → holds (fun π => (o π).map f)

/-- All observations, still with the bound in the profile. -/
def unrestricted : Rule D Fml X := ⟨fun _ => True, fun _ _ h => h⟩

variable {D Fml X}

/-- A transition system on a nominal carrier. Extra transition conditions
are specified by the rule. Morphisms are always equivariant. -/
structure System (C : Rule D Fml X) where
  Y : Type u
  [names : Nominal 𝔸 Y]
  next : Y → View D Fml X Y
  bound : ∀ y i, Bounded (D.K i) (next y i).ex
  legal : ∀ y, C.holds fun π => next (π • y)

attribute [instance] System.names

variable {C : Rule D Fml X}

def Commutes (A B : System C) (f : Arrow 𝔸 A.Y B.Y) : Prop :=
  ∀ a, B.next (f a) = (A.next a).map f

def IsFinal (B : System C) : Prop :=
  ∀ A : System C, ∃! f : Arrow 𝔸 A.Y B.Y, Commutes A B f

end Silmaril.SSA.ResumptionModel
