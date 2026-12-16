module

public import Silmaril.SSA.CalculusInstitution.KleisliImageIndexed
public import Silmaril.SSA.CalculusInstitution.KleisliImageObservation
public import Silmaril.SSA.CalculusInstitution.KleisliImageSurjectivity
public import Silmaril.SSA.Krishnaswami.Model.RelMonad.Thms

/-!
# Can equations axiomatize the Kleisli image?

The coordinate projection and constant inclusion give an exact
comparison of equational consequence. The failure of definability
over Set is a new result using Neel Krishnaswami's relational model.
-/

@[expose] public section

namespace Silmaril.SSA.CalculusInstitution.Freyd.KleisliImage

open CategoryTheory
open _root_.SSA (Sig IndexedElgotFreyd Distributive Interp)
open _root_.SSA.TypeModel (rel powerset relEquiv)

universe u v z
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
  {L : Language.{1, 0, 0} Sig} {F : Fragment.{v, v, u, z} L} {S : Sig}

/-- Work with all interpretations and their isomorphisms on one background. -/
abbrev fixed (F : Fragment.{v, v, u, z} L) (K : IndexedElgotFreyd.{v} V) :=
  F.withIsos (fun _ : Unit => K)

variable (V S)

/-- The essential image as a class of models for the institution's Galois connection. -/
def imageSet : Set (Categorical V S) := {I | (embed V S).essImage I}

variable {V S} (h : Pointwise V F)
include h

/-- Even arbitrary nonconstant assignments in the sequence background
give exactly the same consequence relation as the original background. -/
theorem sequence_entails_iff (K : IndexedElgotFreyd.{v} V) (Γ : Set (Sentence L S)) (p : Sentence L S) :
    ((fixed F (sequences K)).room S).Entails Γ p ↔ ((fixed F K).room S).Entails Γ p :=
  ⟨fun a I b => (sat_constant h I.interp p).mp (a ⟨(), constantInterp K I.interp⟩
      (fun q hq => (sat_constant h I.interp q).mpr (b q hq))),
   fun a I b => (sat_sequence h I.interp p).mpr fun n =>
     a ⟨(), point I.interp n⟩ (fun q hq => (sat_sequence h I.interp q).mp (b q hq) n)⟩

/-- Every equation true throughout the image holds in the constant lift of
every member, whether or not that lift belongs to the image. -/
theorem constant_models_theory (I : Categorical V S) (hi : (embed V S).essImage I) :
    let R := (F.categoricalIsos V).room S
    (⟨sequences I.bg, constantInterp I.bg I.interp⟩ : Categorical V S) ∈
      R.modelsOf (R.theoryOf (imageSet V S)) :=
  fun p hp => (sat_constant h I.interp p).mpr (hp I hi)

/-- If the image is an equationally closed class of models, all its
members have thin computation categories. -/
theorem thin_of_closed (hc : ((F.categoricalIsos V).room S).IsClosedModels (imageSet V S))
    (I : Categorical V S) (hi : (embed V S).essImage I) : Thin I.bg := by
  have hm := constant_models_theory h I hi
  dsimp only at hm; rw [hc] at hm
  exact (sequences_representable_iff I.bg).mp ((essImage_iff _).mp hm)

omit h

theorem rel_representable : Representable rel.{u}.toIndexedFreyd :=
  ((ofMonad powerset.toStrongMonad).pull relEquiv).representable

theorem rel_not_thin : ¬ Thin rel.{u} :=
  fun a => rel_unrepresented ((sequences_representable_iff rel).mpr a PUnit)

variable {G : Fragment.{u, u, u + 1, z} L} (hg : Pointwise (Type u) G)
include hg

/-- Over Set the empty groupoids are the only components in which
the Kleisli image is the class of models of its theory. -/
theorem set_closed_iff (S : Sig) :
    ((G.categoricalIsos (Type u)).room S).IsClosedModels (imageSet (Type u) S) ↔
      IsEmpty (Categorical (Type u) S) :=
  ⟨fun hc => ⟨fun I => rel_not_thin (thin_of_closed hg hc (loopModel I rel)
      ((essImage_iff _).mpr rel_representable))⟩,
   fun he => Set.ext fun I => (he.false I).elim⟩

/-- No set of equations, even infinitely many with arbitrary local links,
can characterize membership at an inhabited Set signature. -/
theorem set_not_axiomatizable (I : Categorical (Type u) S) (Γ : Set (Sentence L S)) :
    ((G.categoricalIsos (Type u)).room S).modelsOf Γ ≠ imageSet (Type u) S :=
  fun he => ((set_closed_iff hg S).mp
    (he ▸ ((G.categoricalIsos (Type u)).room S).modelsOf_isClosedModels Γ)).false I

namespace Indexed

open Silmaril.SSA.IndexedProducts (TermPresentation)
open _root_.SSA.Indexed (Dialect Profile institution)

variable {d : Dialect} {T : _root_.SSA.Indexed.Signature d} (P : TermPresentation L)

/-- Classes modulo identical expansion cannot test representability either. -/
theorem set_not_axiomatizable (I : Categorical (Type u) (Profile.expand T))
    (Γ : Set (Sentence P.language (Profile.expand T))) :
    ((institution d P (G.categoricalIsos (Type u))).obj T).modelsOf Γ ≠
      imageSet (Type u) (Profile.expand T) :=
  KleisliImage.set_not_axiomatizable (Pointwise.inherited hg (lower P)) I Γ

omit hg
include h

theorem sequence_entails_iff (K : IndexedElgotFreyd.{v} V)
    (Γ : Set (Sentence P.language (Profile.expand T))) (p : Sentence P.language (Profile.expand T)) :
    ((institution d P (fixed F (sequences K))).obj T).Entails Γ p ↔
      ((institution d P (fixed F K)).obj T).Entails Γ p :=
  KleisliImage.sequence_entails_iff (Pointwise.inherited h (lower P)) K Γ p

end Indexed
end Silmaril.SSA.CalculusInstitution.Freyd.KleisliImage
