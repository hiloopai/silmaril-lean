module

public import Silmaril.Logic.Ephemeris.Defs
public import Silmaril.Logic.Fragments.Institution.Thms

@[expose] public section

namespace Silmaril.Logic.Ephemeris.Proofs

open CategoryTheory Silmaril.Logic.Institution Silmaril.Logic.Fragments

variable {A B C TT UT1 : Type}

theorem atomCorridor_id (A TT UT1 : Type) :
    atomCorridor (TT := TT) (UT1 := UT1) (id : A → A) = 𝟙 (atomRoom A TT UT1) := by
  apply Room.hom_ext
  · exact funext fun a => by cases a <;> rfl
  · exact CategoryTheory.Functor.ext (fun _ => rfl)
      (fun _ _ _ => @Subsingleton.elim _ (Discrete.instSubsingletonDiscreteHom _ _) _ _)

theorem atomCorridor_comp (f : A → B) (g : B → C) :
    atomCorridor (TT := TT) (UT1 := UT1) (g ∘ f) = atomCorridor f ≫ atomCorridor g := by
  apply Room.hom_ext
  · exact funext fun a => by cases a <;> rfl
  · exact CategoryTheory.Functor.ext (fun _ => rfl)
      (fun _ _ _ => @Subsingleton.elim _ (Discrete.instSubsingletonDiscreteHom _ _) _ _)

theorem observationAtomCorridor_id (A TT UT1 : Type) :
    observationAtomCorridor (TT := TT) (UT1 := UT1) (id : A → A) =
      𝟙 (observationAtomRoom A TT UT1) := by
  apply Room.hom_ext
  · funext a
    cases a with
    | legacy a => cases a <;> rfl
    | inRegion query _ => cases query <;> rfl
  · exact congrArg (fun c : atomRoom A TT UT1 ⟶ atomRoom A TT UT1 => c.mod)
      (atomCorridor_id A TT UT1)

theorem observationAtomCorridor_comp (f : A → B) (g : B → C) :
    observationAtomCorridor (TT := TT) (UT1 := UT1) (g ∘ f) =
      observationAtomCorridor f ≫ observationAtomCorridor g := by
  apply Room.hom_ext
  · funext a
    cases a with
    | legacy a => cases a <;> rfl
    | inRegion query _ => cases query <;> rfl
  · exact congrArg (fun c : atomRoom A TT UT1 ⟶ atomRoom C TT UT1 => c.mod)
      (atomCorridor_comp f g)

theorem observationEmbedding_naturality (f : A → B) :
    corridor f ≫ observationEmbedding B TT UT1 =
      observationEmbedding A TT UT1 ≫ observationCorridor f := by
  let F := conjunctionNegation
  change F.corridor (atomCorridor f) ≫ F.corridor (observationAtomEmbedding B TT UT1) =
    F.corridor (observationAtomEmbedding A TT UT1) ≫ F.corridor (observationAtomCorridor f)
  rw [← F.corridor_comp, ← F.corridor_comp]
  rfl

theorem includeSolarBodies_injective (Extra : Type) :
    Function.Injective (includeSolarBodies Extra) := by
  intro a b h
  rcases a with (a | a) <;> rcases b with (b | b) <;> cases a <;> cases b <;>
    first | rfl | cases h

theorem reduct_surjective (f : A → B) (hf : Function.Injective f) :
    Function.Surjective (Model.reduct (TT := TT) (UT1 := UT1) f) := by
  intro M
  let fallback : B → TT → Vec3 := fun _ _ _ => 0
  refine ⟨⟨Function.extend f M.position fallback, M.toEarthFixed⟩, ?_⟩
  change Model.mk (fun a => Function.extend f M.position fallback (f a)) M.toEarthFixed = M
  rw [show (fun a => Function.extend f M.position fallback (f a)) = M.position from
    funext (hf.extend_apply _ _)]

theorem ofEarthRelative_earthFixed (earthPosition : TT → Vec3) (relative : A → TT → Vec3)
    (orient : TT → UT1 → Vec3 → Vec3) (body : A) (tt : TT) (ut1 : UT1) :
    (Model.ofEarthRelative earthPosition relative orient).earthFixedDisplacement
      (some body) none tt ut1 = orient tt ut1 (relative body tt) := by
  apply congrArg (orient tt ut1)
  funext i
  exact add_sub_cancel_right (relative body tt i) (earthPosition tt i)

end Silmaril.Logic.Ephemeris.Proofs
