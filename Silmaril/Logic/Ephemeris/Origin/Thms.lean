module

public import Silmaril.Logic.Ephemeris.Origin.Defs
public import Silmaril.Prelude.Geometry3.Thms
import Silmaril.Proofs.Logic.Ephemeris.Origin

@[expose] public section
namespace Silmaril.Logic.Ephemeris

open CategoryTheory Silmaril.Logic.Institution

variable {A B C TT UT1 : Type}

@[simp] theorem Model.shiftOrigin_zero (M : Model A TT UT1) : M.shiftOrigin 0 = M := by
  refine congrArg (fun position => Model.mk position M.toEarthFixed) ?_
  funext b t
  exact sub_zero _

theorem Model.shiftOrigin_comp (M : Model A TT UT1) (o p : TT → Vec3) :
    (M.shiftOrigin o).shiftOrigin p = M.shiftOrigin (o + p) :=
  Proofs.shiftOrigin_comp M o p

@[simp] theorem Model.shiftOrigin_inverse (M : Model A TT UT1) (o : TT → Vec3) :
    (M.shiftOrigin o).shiftOrigin (-o) = M := by
  rw [Model.shiftOrigin_comp, add_neg_cancel, Model.shiftOrigin_zero]

theorem Model.shiftOrigin_reduct (M : Model B TT UT1) (o : TT → Vec3) (f : A → B) :
    (M.shiftOrigin o).reduct f = (M.reduct f).shiftOrigin o := rfl

theorem Model.shiftOrigin_displacement (M : Model A TT UT1) (o : TT → Vec3) (a b : A) (t : TT) :
    (M.shiftOrigin o).position a t - (M.shiftOrigin o).position b t =
      M.position a t - M.position b t :=
  Proofs.shiftOrigin_displacement M o a b t

theorem Model.shiftOrigin_distance (M : Model A TT UT1) (o : TT → Vec3) (a b : A) (t : TT) :
    Geometry3.distance ((M.shiftOrigin o).position a t) ((M.shiftOrigin o).position b t) =
      Geometry3.distance (M.position a t) (M.position b t) := by
  simp only [Geometry3.distance_eq_norm_sub, Model.shiftOrigin_displacement]

theorem Model.shiftOrigin_earthFixed (M : Model A TT UT1) (o : TT → Vec3) (a b : A)
    (t : TT) (u : UT1) :
    (M.shiftOrigin o).earthFixedDisplacement a b t u = M.earthFixedDisplacement a b t u :=
  congrArg (M.toEarthFixed t u) (M.shiftOrigin_displacement o a b t)

theorem Model.centerAt_formula (M : Model A TT UT1) (a b target : A) (t : TT) :
    (M.centerAt b).position target t =
      (M.centerAt a).position target t - (M.centerAt a).position b t :=
  (M.shiftOrigin_displacement (M.position a) target b t).symm

@[simp] theorem Model.centerAt_shiftOrigin (M : Model A TT UT1) (o : TT → Vec3) (b : A) :
    (M.shiftOrigin o).centerAt b = M.centerAt b := Proofs.centerAt_shiftOrigin M o b

@[simp] theorem Model.centerAt_reconstruct (M : Model A TT UT1) (b : A) :
    (M.centerAt b).shiftOrigin (-M.position b) = M := M.shiftOrigin_inverse _

theorem Model.centerAt_isCentered (M : Model A TT UT1) (b : A) :
    (M.centerAt b).IsCentered b := fun _ => sub_self _

theorem Model.centerAt_eq_self {M : Model A TT UT1} {b : A} (h : M.IsCentered b) :
    M.centerAt b = M := by
  change M.shiftOrigin (M.position b) = M
  rw [show M.position b = 0 from funext h, Model.shiftOrigin_zero]

theorem Model.centerAt_reduct (M : Model B TT UT1) (f : A → B) (a : A) :
    (M.centerAt (f a)).reduct f = (M.reduct f).centerAt a := rfl

theorem Model.ofEarthRelative_centerAt (earth : TT → Vec3) (relative : A → TT → Vec3)
    (orient : TT → UT1 → Vec3 → Vec3) :
    (Model.ofEarthRelative earth relative orient).centerAt none =
      Model.ofEarthRelative (fun _ => 0) relative orient :=
  Proofs.ofEarthRelative_centerAt earth relative orient

def CenteredModel.ofModel (S : AnchoredSignature) (M : Model S.Body TT UT1) :
    CenteredModel S TT UT1 := ⟨M.centerAt S.origin, M.centerAt_isCentered S.origin⟩

theorem restrictedCorridor_id (P : Model A TT UT1 → Prop)
    (h : ∀ M, P M → P (M.reduct id)) :
    restrictedCorridor id h = 𝟙 (restrictedRoom P) := Proofs.restrictedCorridor_id P h

theorem restrictedCorridor_comp (f : A → B) (g : B → C)
    {P : Model A TT UT1 → Prop} {Q : Model B TT UT1 → Prop} {R : Model C TT UT1 → Prop}
    (hf : ∀ M, Q M → P (M.reduct f)) (hg : ∀ M, R M → Q (M.reduct g)) :
    restrictedCorridor (g ∘ f) (fun M h => hf (M.reduct g) (hg M h)) =
      restrictedCorridor f hf ≫ restrictedCorridor g hg :=
  Proofs.restrictedCorridor_comp f g hf hg

def centeredCorridor {S T : AnchoredSignature} (f : S ⟶ T) :
    centeredRoom S TT UT1 ⟶ centeredRoom T TT UT1 :=
  restrictedCorridor (AnchoredSignature.bodyMap f) fun M h t =>
    (congrArg (fun b => M.position b t) (AnchoredSignature.Hom.origin_eq f)).trans (h t)

/-- Centered ephemeris rooms over embeddings that preserve the named origin. -/
def centeredInstitution (TT UT1 : Type) : AnchoredSignature ⥤ Room.{0, 0, 0} where
  obj S := centeredRoom S TT UT1
  map f := centeredCorridor f
  map_id _ := restrictedCorridor_id _ _
  map_comp f g := restrictedCorridor_comp (AnchoredSignature.bodyMap f)
    (AnchoredSignature.bodyMap g) _ _

end Silmaril.Logic.Ephemeris
