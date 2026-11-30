module

public import Silmaril.Logic.Ephemeris.Origin.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Mass-weighted barycentric ephemerides

A mass support is a caller-supplied finite set with nonnegative, time-independent
masses in a common mass unit and strictly positive total mass. At each position
epoch the barycentre is computed in the model's common axes and length unit.
The definition specifies the centroid of these inputs. Identifying that centroid
with a physical ephemeris origin is an application hypothesis.
-/

@[expose] public section
namespace Silmaril.Logic.Ephemeris

open CategoryTheory Silmaril.Logic.Institution
open scoped BigOperators

noncomputable section

structure MassSupport (A : Type) where
  bodies : Finset A
  mass : A → ℝ
  nonnegative : ∀ b ∈ bodies, 0 ≤ mass b
  total_pos : 0 < ∑ b ∈ bodies, mass b

variable {A B TT UT1 : Type}

def MassSupport.total (w : MassSupport A) : ℝ := ∑ b ∈ w.bodies, w.mass b

def MassSupport.moment (w : MassSupport A) (position : A → Vec3) : Vec3 :=
  fun i => ∑ b ∈ w.bodies, w.mass b * position b i

def MassSupport.barycentre (w : MassSupport A) (position : A → Vec3) : Vec3 :=
  fun i => w.moment position i / w.total

/-- The smaller signature retains exactly the support and masses of the bigger one. -/
structure MassSupport.Compatible (f : A ↪ B) (w : MassSupport A) (v : MassSupport B) : Prop where
  bodies_eq : w.bodies.map f = v.bodies
  mass_eq : ∀ b ∈ w.bodies, w.mass b = v.mass (f b)

def Model.barycentre (M : Model A TT UT1) (w : MassSupport A) (t : TT) : Vec3 :=
  w.barycentre (fun b => M.position b t)

def Model.barycentric (M : Model A TT UT1) (w : MassSupport A) : Model A TT UT1 :=
  M.shiftOrigin (M.barycentre w)

def Model.IsBarycentric (M : Model A TT UT1) (w : MassSupport A) : Prop :=
  ∀ t, w.moment (fun b => M.position b t) = 0

structure BarycentricSignature where
  Body : Type
  weights : MassSupport Body

@[ext] structure BarycentricSignature.Hom (S T : BarycentricSignature) where
  body : S.Body ↪ T.Body
  compatible : MassSupport.Compatible body S.weights T.weights

abbrev BarycentricModel (S : BarycentricSignature) (TT UT1 : Type) :=
  { M : Model S.Body TT UT1 // M.IsBarycentric S.weights }

def barycentricRoom (S : BarycentricSignature) (TT UT1 : Type) : Room.{0, 0, 0} :=
  restrictedRoom (fun M : Model S.Body TT UT1 => M.IsBarycentric S.weights)

end
end Silmaril.Logic.Ephemeris
