module

public import Silmaril.Logic.Ephemeris.Defs
public import Silmaril.Logic.Fragments.Institution.Thms
import Silmaril.Proofs.Logic.Ephemeris.Transport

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

end Silmaril.Logic.Ephemeris
