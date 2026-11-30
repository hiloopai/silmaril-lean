module

public import Silmaril.Logic.Ephemeris.Defs

/-! # Origins in ephemeris models

An origin trajectory gives the new origin in the old Cartesian axes at each position epoch.
Position and origin coordinates use the same length unit and epoch index. Changing origin
keeps the axes, time-scale arguments and Earth-fixed orientation provider. An application
supplies any time-scale conversion and the valid TT/UT1 pairings for that provider.
-/

@[expose] public section

namespace Silmaril.Logic.Ephemeris

open CategoryTheory Silmaril.Logic.Institution

variable {A B TT UT1 : Type}

/-- Express positions relative to a supplied origin in the same axes. -/
def Model.shiftOrigin (M : Model A TT UT1) (origin : TT → Vec3) : Model A TT UT1 :=
  ⟨fun b t => M.position b t - origin t, M.toEarthFixed⟩

/-- Express positions relative to a named body. -/
def Model.centerAt (M : Model A TT UT1) (body : A) : Model A TT UT1 :=
  M.shiftOrigin (M.position body)

/-- A signature with a named body used as the coordinate origin. -/
structure AnchoredSignature where
  Body : Type
  origin : Body

@[ext] structure AnchoredSignature.Hom (S T : AnchoredSignature) where
  body : S.Body ↪ T.Body
  origin_eq : body S.origin = T.origin

instance : Category AnchoredSignature where
  Hom := AnchoredSignature.Hom
  id S := ⟨Function.Embedding.refl S.Body, rfl⟩
  comp f g := ⟨f.body.trans g.body, (congrArg g.body f.origin_eq).trans g.origin_eq⟩

def AnchoredSignature.bodyMap {S T : AnchoredSignature} (f : S ⟶ T) : S.Body ↪ T.Body :=
  AnchoredSignature.Hom.body f

def EarthSignature.anchored (S : EarthSignature) : AnchoredSignature :=
  ⟨S.Body, S.earth⟩

/-- The Sun is a specific member of the solar catalogue. Extra IDs extend that catalogue. -/
def sunAnchored (Extra : Type) : AnchoredSignature :=
  ⟨(solarSystem Extra).Body, some (.inl .sun)⟩

def Model.IsCentered (M : Model A TT UT1) (body : A) : Prop :=
  ∀ t, M.position body t = 0

abbrev CenteredModel (S : AnchoredSignature) (TT UT1 : Type) :=
  { M : Model S.Body TT UT1 // M.IsCentered S.origin }

abbrev HeliocentricModel (Extra TT UT1 : Type) := CenteredModel (sunAnchored Extra) TT UT1

/-- Retain the ephemeris language and restrict the model objects by a predicate. -/
def restrictedRoom (P : Model A TT UT1 → Prop) : Room.{0, 0, 0} :=
  ⟨Sentence A TT UT1, Cat.of (Discrete { M // P M }),
    fun M φ => (room A TT UT1).Sat (Discrete.mk M.as.val) φ⟩

/-- A body map induces a corridor when its reduct preserves the model predicate. -/
def restrictedCorridor (f : A → B) {P : Model A TT UT1 → Prop} {Q : Model B TT UT1 → Prop}
    (h : ∀ M, Q M → P (M.reduct f)) : restrictedRoom P ⟶ restrictedRoom Q where
  sen := (corridor f).sen
  mod := Discrete.functor fun M => Discrete.mk ⟨M.val.reduct f, h M.val M.property⟩
  sat M φ := (corridor f).sat (Discrete.mk M.as.val) φ

def centeredRoom (S : AnchoredSignature) (TT UT1 : Type) : Room.{0, 0, 0} :=
  restrictedRoom (fun M : Model S.Body TT UT1 => M.IsCentered S.origin)

abbrev heliocentricRoom (Extra TT UT1 : Type) := centeredRoom (sunAnchored Extra) TT UT1

end Silmaril.Logic.Ephemeris
