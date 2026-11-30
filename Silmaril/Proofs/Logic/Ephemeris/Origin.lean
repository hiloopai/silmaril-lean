module

public import Silmaril.Logic.Ephemeris.Origin.Defs
public import Silmaril.Logic.Ephemeris.Thms

@[expose] public section
namespace Silmaril.Logic.Ephemeris.Proofs

open CategoryTheory Silmaril.Logic.Institution

variable {A B C TT UT1 : Type}

theorem shiftOrigin_comp (M : Model A TT UT1) (o p : TT → Vec3) :
    (M.shiftOrigin o).shiftOrigin p = M.shiftOrigin (o + p) := by
  refine congrArg (fun position => Model.mk position M.toEarthFixed) ?_
  funext b t i
  exact sub_sub _ _ _

theorem shiftOrigin_displacement (M : Model A TT UT1) (o : TT → Vec3) (a b : A) (t : TT) :
    (M.shiftOrigin o).position a t - (M.shiftOrigin o).position b t =
      M.position a t - M.position b t := by
  funext i
  exact sub_sub_sub_cancel_right _ _ _

theorem centerAt_shiftOrigin (M : Model A TT UT1) (o : TT → Vec3) (b : A) :
    (M.shiftOrigin o).centerAt b = M.centerAt b := by
  refine congrArg (fun position => Model.mk position M.toEarthFixed) ?_
  funext a t
  exact shiftOrigin_displacement M o a b t

theorem restrictedCorridor_id (P : Model A TT UT1 → Prop)
    (h : ∀ M, P M → P (M.reduct id)) :
    restrictedCorridor id h = 𝟙 (restrictedRoom P) := by
  apply Room.hom_ext
  · exact congrArg (fun c : room A TT UT1 ⟶ room A TT UT1 => c.sen)
      ((bodyInstitution TT UT1).map_id A)
  · exact CategoryTheory.Functor.ext (fun _ => rfl)
      (fun _ _ _ => @Subsingleton.elim _ (Discrete.instSubsingletonDiscreteHom _ _) _ _)

theorem restrictedCorridor_comp (f : A → B) (g : B → C)
    {P : Model A TT UT1 → Prop} {Q : Model B TT UT1 → Prop} {R : Model C TT UT1 → Prop}
    (hf : ∀ M, Q M → P (M.reduct f)) (hg : ∀ M, R M → Q (M.reduct g)) :
    restrictedCorridor (g ∘ f) (fun M h => hf (M.reduct g) (hg M h)) =
      restrictedCorridor f hf ≫ restrictedCorridor g hg := by
  apply Room.hom_ext
  · exact congrArg (fun c : room A TT UT1 ⟶ room C TT UT1 => c.sen)
      ((bodyInstitution TT UT1).map_comp (TypeCat.ofHom f) (TypeCat.ofHom g))
  · exact CategoryTheory.Functor.ext (fun _ => rfl)
      (fun _ _ _ => @Subsingleton.elim _ (Discrete.instSubsingletonDiscreteHom _ _) _ _)

theorem ofEarthRelative_centerAt (earth : TT → Vec3) (relative : A → TT → Vec3)
    (orient : TT → UT1 → Vec3 → Vec3) :
    (Model.ofEarthRelative earth relative orient).centerAt none =
      Model.ofEarthRelative (fun _ => 0) relative orient := by
  refine congrArg (fun position => Model.mk position orient) ?_
  funext b t i
  cases b with
  | none => exact sub_self _
  | some b => simp [Model.ofEarthRelative]

end Silmaril.Logic.Ephemeris.Proofs
