module

public import Silmaril.Logic.Fragments.Institution.Defs
public import Silmaril.Logic.Institution.SetSentences.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.CategoryTheory.ComposableArrows.Basic
public import Mathlib.Logic.Embedding.Basic

/-! # Ephemeris observations

The coordinate types `TT` and `UT1` are supplied by the caller. An astronomy adapter
can instantiate the following with its own `TerrestrialTime` and `UT1Instant` types.

```lean
def adapt (positions : ESMBody → TerrestrialTime → Vec3)
    (orient : TerrestrialTime → UT1Instant → Vec3 → Vec3) :
    Model ESMBody TerrestrialTime UT1Instant :=
  { position := positions, toEarthFixed := orient }
```

Keep both coordinates explicit in a displacement query. The adapter handles time-scale
conversions and supplies functions on their supported query domains. Model positions are
absolute coordinates relative to a caller-chosen common origin and Cartesian axes.
The orientation maps displacements in those axes to Earth-fixed Cartesian axes.
Positions, displacements and bounds use one caller-chosen length unit (for example, km). Body maps preserve all these conventions.

The model type admits all such functions. A physical application can express
dynamics, valid pairings of time coordinates, coverage or rotation laws as separate
hypotheses or model restrictions.
-/

@[expose] public section

namespace Silmaril.Logic.Ephemeris

open CategoryTheory Silmaril.Logic.Institution Silmaril.Logic.Fragments

abbrev Vec3 := Fin 3 → ℝ

structure Model (Body TT UT1 : Type) where
  position : Body → TT → Vec3
  toEarthFixed : TT → UT1 → Vec3 → Vec3

variable {A B TT UT1 : Type}

/-- The displacement from `origin` to `target`, expressed in Earth-fixed axes.
Choose Earth as `origin` for a geocentric displacement. -/
def Model.earthFixedDisplacement (M : Model A TT UT1) (target origin : A) (tt : TT) (ut1 : UT1) :
    Vec3 :=
  M.toEarthFixed tt ut1 (fun i => M.position target tt i - M.position origin tt i)

/-- Restrict the position provider along a body-name map and use the same orientation. -/
def Model.reduct (f : A → B) (M : Model B TT UT1) : Model A TT UT1 :=
  ⟨fun body tt => M.position (f body) tt, M.toEarthFixed⟩

inductive Atom (Body TT UT1 : Type) where
  | positionEq (body : Body) (tt : TT) (value : Vec3)
  | earthFixedLe (target origin : Body) (tt : TT) (ut1 : UT1) (axis : Fin 3) (bound : ℝ)

def Atom.map (f : A → B) : Atom A TT UT1 → Atom B TT UT1
  | .positionEq body tt value => .positionEq (f body) tt value
  | .earthFixedLe target origin tt ut1 axis bound =>
      .earthFixedLe (f target) (f origin) tt ut1 axis bound

def Atom.Holds (M : Model A TT UT1) : Atom A TT UT1 → Prop
  | .positionEq body tt value => M.position body tt = value
  | .earthFixedLe target origin tt ut1 axis bound =>
      M.earthFixedDisplacement target origin tt ut1 axis ≤ bound

def atomRoom (Body TT UT1 : Type) : Room.{0, 0, 0} :=
  ⟨Atom Body TT UT1, Cat.of (Discrete (Model Body TT UT1)), fun M a => a.Holds M.as⟩

def atomCorridor (f : A → B) : atomRoom A TT UT1 ⟶ atomRoom B TT UT1 where
  sen := Atom.map f
  mod := Discrete.functor fun M => Discrete.mk (Model.reduct f M)
  sat _ a := by cases a <;> rfl

abbrev Sentence (Body TT UT1 : Type) := ConjNeg (Atom Body TT UT1)

def room (Body TT UT1 : Type) : Room.{0, 0, 0} :=
  conjunctionNegation.room (atomRoom Body TT UT1)

def corridor (f : A → B) : room A TT UT1 ⟶ room B TT UT1 :=
  conjunctionNegation.corridor (atomCorridor f)

/-- An Earth-anchored signature has a distinguished Earth reference and arbitrary
named targets. `none` is Earth and `some target` names a target. -/
structure EarthSignature where
  Target : Type

abbrev EarthSignature.Body (S : EarthSignature) := Option S.Target

def EarthSignature.earth (S : EarthSignature) : S.Body := none

/-- A signature arrow embeds the target names, keeping them distinct from each other and Earth. -/
instance : Category EarthSignature where
  Hom S T := S.Target ↪ T.Target
  id S := Function.Embedding.refl S.Target
  comp f g := f.trans g

def EarthSignature.targetMap {S T : EarthSignature} (f : S ⟶ T) : S.Target ↪ T.Target :=
  f

def EarthSignature.bodyMap {S T : EarthSignature} (f : S ⟶ T) : S.Body ↪ T.Body :=
  (EarthSignature.targetMap f).optionMap

/-- Convert Earth-relative input in the model's common axes to absolute coordinates
using Earth's supplied trajectory. Pass the zero trajectory to put the origin at Earth.
Earth-fixed orientation is applied at query time. -/
def Model.ofEarthRelative (earthPosition : TT → Vec3) (relative : A → TT → Vec3)
    (orient : TT → UT1 → Vec3 → Vec3) : Model (Option A) TT UT1 :=
  ⟨fun
    | none => earthPosition
    | some body => fun tt i => relative body tt i + earthPosition tt i,
    orient⟩

/-- Named solar-system targets. The Earth reference is supplied by `EarthSignature`. -/
inductive SolarTarget where
  | sun | moon | mercury | venus | mars | jupiter | saturn | uranus | neptune

def solarSystem (Extra : Type) : EarthSignature := ⟨SolarTarget ⊕ Extra⟩

def earthMoon : EarthSignature := ⟨Unit⟩

def earthSatellites (Id : Type) : EarthSignature := ⟨Id⟩

def earthMoonSatellites (Id : Type) : EarthSignature := ⟨Unit ⊕ Id⟩

def includeEarthMoon (Id : Type) : earthMoon ⟶ earthMoonSatellites Id :=
  Function.Embedding.inl

def includeEarthSatellites (Id : Type) : earthSatellites Id ⟶ earthMoonSatellites Id :=
  Function.Embedding.inr

/-- Interpret Moon as the catalogue's Moon and satellite identifiers as its extra targets. -/
def includeMoonSatellites (Id : Type) : earthMoonSatellites Id ⟶ solarSystem Id :=
  Function.Embedding.sumMap ⟨fun _ : Unit => SolarTarget.moon, fun _ _ _ => Subsingleton.elim _ _⟩
    (Function.Embedding.refl Id)

inductive ESBody where
  | earth | sun

abbrev ESMBody := ESBody ⊕ Unit

def includeBody : ESBody → ESMBody := Sum.inl

def moon : ESMBody := Sum.inr ()

/-- Interpret the original Earth/Sun/Moon names in the extensible solar catalogue. -/
def includeSolarBodies (Extra : Type) : ESMBody → (solarSystem Extra).Body
  | .inl .earth => (solarSystem Extra).earth
  | .inl .sun => some (.inl .sun)
  | .inr () => some (.inl .moon)

/-- Extend the unrestricted base model with a caller-supplied Moon trajectory. -/
def Model.extend (M : Model ESBody TT UT1) (moonPosition : TT → Vec3) : Model ESMBody TT UT1 :=
  ⟨Sum.elim M.position (fun _ => moonPosition), M.toEarthFixed⟩

abbrev esRoom (TT UT1 : Type) := room ESBody TT UT1

abbrev esmRoom (TT UT1 : Type) := room ESMBody TT UT1

def extendCorridor (TT UT1 : Type) : esRoom TT UT1 ⟶ esmRoom TT UT1 :=
  corridor includeBody

/-- A sentence set holds when every member holds. Translation takes its direct image. -/
def setExtendCorridor (TT UT1 : Type) :
    SetSentences.room (esRoom TT UT1) ⟶ SetSentences.room (esmRoom TT UT1) :=
  SetSentences.corridor (extendCorridor TT UT1)

/-- Signature zero is Earth/Sun and signature one adds Moon. -/
def roomDiagram (TT UT1 : Type) : Fin 2 ⥤ Room.{0, 0, 0} :=
  ComposableArrows.mk₁ (extendCorridor TT UT1)

def setRoomDiagram (TT UT1 : Type) : Fin 2 ⥤ Room.{0, 0, 0} :=
  SetSentences.institution (roomDiagram TT UT1)

end Silmaril.Logic.Ephemeris
