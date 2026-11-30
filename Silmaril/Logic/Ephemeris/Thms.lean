module

public import Silmaril.Logic.Ephemeris.Defs
public import Silmaril.Logic.Fragments.Institution.Thms
public import Silmaril.Prelude.Geometry3.Thms
import Silmaril.Proofs.Logic.Ephemeris.Transport
import Silmaril.Proofs.Logic.Ephemeris.Observations

@[expose] public section

namespace Silmaril.Logic.Ephemeris

open CategoryTheory Silmaril.Logic.Institution Silmaril.Logic.Fragments

variable {A B C TT UT1 : Type}

@[simp] theorem Model.reduct_id (M : Model A TT UT1) : M.reduct id = M := rfl

theorem Model.reduct_comp (M : Model C TT UT1) (f : A → B) (g : B → C) :
    M.reduct (g ∘ f) = (M.reduct g).reduct f := rfl

theorem atomCorridor_id (A TT UT1 : Type) :
    atomCorridor (TT := TT) (UT1 := UT1) (id : A → A) = 𝟙 (atomRoom A TT UT1) :=
  Proofs.atomCorridor_id A TT UT1

theorem atomCorridor_comp (f : A → B) (g : B → C) :
    atomCorridor (TT := TT) (UT1 := UT1) (g ∘ f) = atomCorridor f ≫ atomCorridor g :=
  Proofs.atomCorridor_comp f g

def atomInstitution (TT UT1 : Type) : Type ⥤ Room.{0, 0, 0} where
  obj Body := atomRoom Body TT UT1
  map f := atomCorridor f
  map_id A := atomCorridor_id A TT UT1
  map_comp f g := atomCorridor_comp f g

/-- The original ephemeris rooms, indexed by arbitrary body types and functions. -/
def bodyInstitution (TT UT1 : Type) : Type ⥤ Room.{0, 0, 0} :=
  conjunctionNegation.institution (atomInstitution TT UT1)

/-- Earth and target names interpreted as ordinary bodies. -/
def EarthSignature.bodies : EarthSignature ⥤ Type where
  obj S := S.Body
  map f := TypeCat.ofHom (EarthSignature.bodyMap f)
  map_id _ := by ext x; cases x <;> rfl
  map_comp _ _ := by ext x; cases x <;> rfl

def earthInstitution (TT UT1 : Type) : EarthSignature ⥤ Room.{0, 0, 0} :=
  EarthSignature.bodies ⋙ bodyInstitution TT UT1

@[simp] theorem EarthSignature.bodyMap_earth {S T : EarthSignature} (f : S ⟶ T) :
    EarthSignature.bodyMap f S.earth = T.earth := rfl

/-- Restricting an adapted provider keeps the Earth trajectory and the same orientation. -/
theorem Model.reduct_ofEarthRelative {S T : EarthSignature} (f : S ⟶ T)
    (earthPosition : TT → Vec3) (relative : T.Target → TT → Vec3)
    (orient : TT → UT1 → Vec3 → Vec3) :
    (Model.ofEarthRelative earthPosition relative orient).reduct (EarthSignature.bodyMap f) =
      Model.ofEarthRelative earthPosition (relative ∘ EarthSignature.targetMap f) orient := by
  refine congrArg (fun position => Model.mk position orient) ?_
  funext body
  cases body <;> rfl

@[simp] theorem Model.ofEarthRelative_earthFixed (earthPosition : TT → Vec3)
    (relative : A → TT → Vec3) (orient : TT → UT1 → Vec3 → Vec3)
    (body : A) (tt : TT) (ut1 : UT1) :
    (Model.ofEarthRelative earthPosition relative orient).earthFixedDisplacement
      (some body) none tt ut1 = orient tt ut1 (relative body tt) :=
  Proofs.ofEarthRelative_earthFixed earthPosition relative orient body tt ut1

/-- Every unrestricted source model extends along an injective body map.
For restricted models, reduct admissibility and existence of admissible expansions
are separate obligations. -/
theorem Model.reduct_surjective (f : A → B) (hf : Function.Injective f) :
    Function.Surjective (Model.reduct (TT := TT) (UT1 := UT1) f) :=
  Proofs.reduct_surjective f hf

theorem corridor_modelExpansive (f : A → B) (hf : Function.Injective f) :
    (corridor (TT := TT) (UT1 := UT1) f).ModelExpansive := by
  intro M
  obtain ⟨N, hN⟩ := Model.reduct_surjective f hf M.as
  exact ⟨Discrete.mk N, congrArg Discrete.mk hN⟩

theorem earthInstitution_modelExpansive {S T : EarthSignature} (f : S ⟶ T) :
    ((earthInstitution TT UT1).map f).ModelExpansive :=
  corridor_modelExpansive (EarthSignature.bodyMap f) (EarthSignature.bodyMap f).injective

theorem includeSolarBodies_injective (Extra : Type) : Function.Injective (includeSolarBodies Extra) :=
  Proofs.includeSolarBodies_injective Extra

/-- The original Earth/Sun/Moon room embeds in the solar catalogue room.
Compose with `extendCorridor` for the original Earth/Sun room. -/
def solarEmbedding (Extra TT UT1 : Type) :
    esmRoom TT UT1 ⟶ room (solarSystem Extra).Body TT UT1 :=
  corridor (includeSolarBodies Extra)

theorem solarEmbedding_modelExpansive (Extra TT UT1 : Type) :
    (solarEmbedding Extra TT UT1).ModelExpansive :=
  corridor_modelExpansive _ (includeSolarBodies_injective Extra)

/-- Translation preserves the truth of a bound on an Earth-fixed component.
For a geocentric solar bound use `target := .sun` and `origin := .earth`. -/
theorem earthFixedLe_sat_iff (M : Model ESMBody TT UT1) (target origin : ESBody)
    (tt : TT) (ut1 : UT1) (axis : Fin 3) (bound : ℝ) :
    (esmRoom TT UT1).Sat (Discrete.mk M)
      ((extendCorridor TT UT1).sen (.atom (.earthFixedLe target origin tt ut1 axis bound))) ↔
    (M.reduct includeBody).earthFixedDisplacement target origin tt ut1 axis ≤ bound :=
  Iff.rfl

/-- All translated sentences in the set hold exactly when the original set holds in the reduct. -/
theorem extension_set_sat_iff (M : Model ESMBody TT UT1) (Γ : Set (esRoom TT UT1).Sen) :
    (SetSentences.room (esmRoom TT UT1)).Sat (Discrete.mk M) ((extendCorridor TT UT1).sen '' Γ) ↔
    (SetSentences.room (esRoom TT UT1)).Sat (Discrete.mk (M.reduct includeBody)) Γ :=
  (setExtendCorridor TT UT1).sat (Discrete.mk M) Γ

theorem extension_modelsOf (Γ : Set (esRoom TT UT1).Sen) :
    (extendCorridor TT UT1).mod.obj ⁻¹' (esRoom TT UT1).modelsOf Γ =
      (esmRoom TT UT1).modelsOf ((extendCorridor TT UT1).sen '' Γ) :=
  (extendCorridor TT UT1).preimage_modelsOf Γ

/-- The expansion uses the supplied trajectory for Moon at every coordinate. -/
@[simp] theorem Model.extend_moon (M : Model ESBody TT UT1) (moonPosition : TT → Vec3) (tt : TT) :
    (M.extend moonPosition).position moon tt = moonPosition tt := rfl

/-- Any chosen Moon trajectory gives an expansion whose reduct is the original model. -/
@[simp] theorem Model.reduct_extend (M : Model ESBody TT UT1) (moonPosition : TT → Vec3) :
    (M.extend moonPosition).reduct includeBody = M := by
  cases M
  rfl

/-- Surjectivity is for the unrestricted model type. For a dynamics-restricted class,
admissibility of the reduct and existence of an admissible expansion require separate proofs. -/
theorem extension_modelExpansive (TT UT1 : Type) : (extendCorridor TT UT1).ModelExpansive := by
  intro M
  let moonPosition : TT → Vec3 := fun _ _ => 0
  exact ⟨Discrete.mk (M.as.extend moonPosition), congrArg Discrete.mk (M.as.reduct_extend moonPosition)⟩

/-- Old-language consequence is preserved and reflected for unrestricted function models. -/
theorem extension_entails_iff (Γ : Set (esRoom TT UT1).Sen) (φ : (esRoom TT UT1).Sen) :
    (esRoom TT UT1).Entails Γ φ ↔
      (esmRoom TT UT1).Entails ((extendCorridor TT UT1).sen '' Γ) ((extendCorridor TT UT1).sen φ) :=
  (extendCorridor TT UT1).entails_map_iff (extension_modelExpansive TT UT1) Γ φ

theorem observationAtomCorridor_id (A TT UT1 : Type) :
    observationAtomCorridor (TT := TT) (UT1 := UT1) (id : A → A) =
      𝟙 (observationAtomRoom A TT UT1) :=
  Proofs.observationAtomCorridor_id A TT UT1

theorem observationAtomCorridor_comp (f : A → B) (g : B → C) :
    observationAtomCorridor (TT := TT) (UT1 := UT1) (g ∘ f) =
      observationAtomCorridor f ≫ observationAtomCorridor g :=
  Proofs.observationAtomCorridor_comp f g

def observationAtomInstitution (TT UT1 : Type) : Type ⥤ Room.{0, 0, 0} where
  obj Body := observationAtomRoom Body TT UT1
  map f := observationAtomCorridor f
  map_id A := observationAtomCorridor_id A TT UT1
  map_comp f g := observationAtomCorridor_comp f g

/-- Ephemeris rooms with region observations, indexed by the same body signatures. -/
def observationInstitution (TT UT1 : Type) : Type ⥤ Room.{0, 0, 0} :=
  conjunctionNegation.institution (observationAtomInstitution TT UT1)

def earthObservationInstitution (TT UT1 : Type) : EarthSignature ⥤ Room.{0, 0, 0} :=
  EarthSignature.bodies ⋙ observationInstitution TT UT1

theorem observationEmbedding_naturality (f : A → B) :
    corridor f ≫ observationEmbedding B TT UT1 =
      observationEmbedding A TT UT1 ≫ observationCorridor f :=
  Proofs.observationEmbedding_naturality f

def observationInclusion (TT UT1 : Type) : bodyInstitution TT UT1 ⟶ observationInstitution TT UT1 where
  app Body := observationEmbedding Body TT UT1
  naturality _ _ f := observationEmbedding_naturality f

@[simp] theorem Observation.map_geocentric {S T : EarthSignature} (f : S ⟶ T)
    (target : S.Target) (tt : TT) (ut1 : UT1) :
    (Observation.geocentric S target tt ut1).map (EarthSignature.bodyMap f) =
      Observation.geocentric T (EarthSignature.targetMap f target) tt ut1 := rfl

/-- Satisfaction commutes with translation for region atoms and all Boolean combinations. -/
theorem observation_sat_iff (f : A → B) (M : Model B TT UT1) (φ : ObservationSentence A TT UT1) :
    (observationRoom B TT UT1).Sat (Discrete.mk M) ((observationCorridor f).sen φ) ↔
      (observationRoom A TT UT1).Sat (Discrete.mk (M.reduct f)) φ :=
  (observationCorridor f).sat (Discrete.mk M) φ

theorem Observation.value_map {frame : ObservationFrame} (query : Observation A TT UT1 frame)
    (f : A → B) (M : Model B TT UT1) : (query.map f).value M = query.value (M.reduct f) := by
  cases query <;> rfl

theorem position_singleton_iff (M : Model A TT UT1) (body : A) (tt : TT) (value : Vec3) :
    (ObservationAtom.inRegion (.position body tt) ⟨{value}⟩).Holds M ↔
      (Atom.positionEq body tt value).Holds M := Iff.rfl

theorem earthFixed_axisUpper_iff (M : Model A TT UT1) (target origin : A) (tt : TT) (ut1 : UT1)
    (axis : Fin 3) (bound : ℝ) :
    (ObservationAtom.inRegion (.earthFixed target origin tt ut1)
        (Region.axisUpper axis bound)).Holds M ↔
      (Atom.earthFixedLe target origin tt ut1 axis bound).Holds M := by
  change dotProduct (Pi.single axis 1) (M.earthFixedDisplacement target origin tt ut1) ≤ bound ↔ _
  simp only [single_dotProduct, one_mul, Atom.Holds]

theorem inRegion_mono {frame : ObservationFrame} (M : Model A TT UT1)
    (query : Observation A TT UT1 frame) {r s : Region frame} (h : r.points ⊆ s.points) :
    (ObservationAtom.inRegion query r).Holds M → (ObservationAtom.inRegion query s).Holds M :=
  fun hr => h hr

theorem inClosedBall_iff {frame : ObservationFrame} (M : Model A TT UT1)
    (query : Observation A TT UT1 frame) (center : Vec3) (radius : ℝ) :
    (ObservationAtom.inRegion query (Region.closedBall frame center radius)).Holds M ↔
      Geometry3.distance (query.value M) center ≤ radius := Iff.rfl

/-- Combine an observation error with a bound on the distance between references. -/
theorem inClosedBall_recenter {frame : ObservationFrame} (M : Model A TT UT1)
    (query : Observation A TT UT1 frame) {x y : Vec3} {r δ : ℝ}
    (hxy : Geometry3.distance x y ≤ δ) :
    (ObservationAtom.inRegion query (Region.closedBall frame x r)).Holds M →
      (ObservationAtom.inRegion query (Region.closedBall frame y (r + δ))).Holds M :=
  fun h => (Geometry3.distance_triangle (query.value M) x y).trans (add_le_add h hxy)

theorem observationCorridor_modelExpansive (f : A → B) (hf : Function.Injective f) :
    (observationCorridor (TT := TT) (UT1 := UT1) f).ModelExpansive :=
  corridor_modelExpansive f hf

theorem earthObservationInstitution_modelExpansive {S T : EarthSignature} (f : S ⟶ T) :
    ((earthObservationInstitution TT UT1).map f).ModelExpansive :=
  earthInstitution_modelExpansive f

theorem observationEmbedding_modelExpansive (Body TT UT1 : Type) :
    (observationEmbedding Body TT UT1).ModelExpansive := fun M => ⟨M, rfl⟩

/-- Adding region syntax preserves and reflects existing consequences over the same models. -/
theorem observationEmbedding_entails_iff (Γ : Set (room A TT UT1).Sen) (φ : (room A TT UT1).Sen) :
    (room A TT UT1).Entails Γ φ ↔
      (observationRoom A TT UT1).Entails ((observationEmbedding A TT UT1).sen '' Γ)
        ((observationEmbedding A TT UT1).sen φ) :=
  (observationEmbedding A TT UT1).entails_map_iff (observationEmbedding_modelExpansive A TT UT1) Γ φ

end Silmaril.Logic.Ephemeris
