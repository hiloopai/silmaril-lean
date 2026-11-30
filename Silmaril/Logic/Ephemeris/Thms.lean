module

public import Silmaril.Logic.Ephemeris.Defs

@[expose] public section

namespace Silmaril.Logic.Ephemeris

open CategoryTheory Silmaril.Logic.Institution

variable {TT UT1 : Type}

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
