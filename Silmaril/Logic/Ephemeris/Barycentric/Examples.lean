module

public import Silmaril.Logic.Ephemeris.Barycentric.Thms
meta import Mathlib.Tactic.NormNum

namespace Silmaril.Logic.Ephemeris

open CategoryTheory Silmaril.Logic.Institution

private def singleMass : MassSupport (Fin 1) where
  bodies := Finset.univ
  mass _ := 1
  nonnegative _ _ := by norm_num
  total_pos := by norm_num [Fin.sum_univ_one]

private def twoMasses : MassSupport (Fin 2) where
  bodies := Finset.univ
  mass b := if b = 0 then 1 else 3
  nonnegative b _ := by split <;> norm_num
  total_pos := by norm_num [Fin.sum_univ_two]

private def twoPositions : Model (Fin 2) Unit Unit :=
  ⟨fun b _ _ => if b = 0 then 0 else 4, fun _ _ v => v⟩

-- The weighted barycentre is 3 in each coordinate.
example : twoPositions.barycentre twoMasses () 0 = 3 := by
  norm_num [Model.barycentre, MassSupport.barycentre, MassSupport.moment, MassSupport.total,
    twoPositions, twoMasses, Fin.sum_univ_two]

-- Retaining the old origin leaves the first body at -3. Recomputing puts it at zero.
example :
    (twoPositions.barycentric twoMasses).reduct Fin.castSuccEmb ≠
      (twoPositions.reduct Fin.castSuccEmb).barycentric singleMass := by
  intro h
  have h0 := congrArg (fun M : Model (Fin 1) Unit Unit => M.position 0 () 0) h
  norm_num [Model.barycentric, Model.shiftOrigin, Model.reduct, Model.barycentre,
    MassSupport.barycentre, MassSupport.moment, MassSupport.total, twoPositions, twoMasses,
    singleMass, Fin.sum_univ_one, Fin.sum_univ_two] at h0

example {S T : BarycentricSignature} {TT UT1 : Type} (f : S ⟶ T)
    (M : BarycentricModel T TT UT1) (φ : Sentence S.Body TT UT1) :
    (barycentricRoom T TT UT1).Sat (Discrete.mk M)
      (((barycentricInstitution TT UT1).map f).sen φ) ↔
      (barycentricRoom S TT UT1).Sat
        (((barycentricInstitution TT UT1).map f).mod.obj (Discrete.mk M)) φ :=
  ((barycentricInstitution TT UT1).map f).sat (Discrete.mk M) φ

end Silmaril.Logic.Ephemeris
