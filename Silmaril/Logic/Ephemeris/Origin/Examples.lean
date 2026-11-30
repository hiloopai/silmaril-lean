module

public import Silmaril.Logic.Ephemeris.Origin.Thms

namespace Silmaril.Logic.Ephemeris

open CategoryTheory Silmaril.Logic.Institution

variable {Extra TT UT1 : Type}

example (M : Model (solarSystem Extra).Body TT UT1) : HeliocentricModel Extra TT UT1 :=
  CenteredModel.ofModel (sunAnchored Extra) M

example (M : Model (solarSystem Extra).Body TT UT1) (t : TT) :
    (M.centerAt (sunAnchored Extra).origin).position (solarSystem Extra).earth t =
      M.position (solarSystem Extra).earth t - M.position (some (.inl .sun)) t :=
  rfl

example (S : EarthSignature) (M : Model S.Body TT UT1) (t : TT) (u : UT1) (body : S.Target) :
    (CenteredModel.ofModel S.anchored M).val.earthFixedDisplacement (some body) S.earth t u =
      M.earthFixedDisplacement (some body) S.earth t u :=
  M.shiftOrigin_earthFixed _ _ _ _ _

example {A B : Type} (f : A ↪ B) :
    sunAnchored A ⟶ sunAnchored B :=
  ⟨(Function.Embedding.sumMap (Function.Embedding.refl SolarTarget) f).optionMap, rfl⟩

example {S T : AnchoredSignature} (f : S ⟶ T) (M : CenteredModel T TT UT1)
    (φ : Sentence S.Body TT UT1) :
    (centeredRoom T TT UT1).Sat (Discrete.mk M) (((centeredInstitution TT UT1).map f).sen φ) ↔
      (centeredRoom S TT UT1).Sat (((centeredInstitution TT UT1).map f).mod.obj (Discrete.mk M)) φ :=
  ((centeredInstitution TT UT1).map f).sat (Discrete.mk M) φ

end Silmaril.Logic.Ephemeris
