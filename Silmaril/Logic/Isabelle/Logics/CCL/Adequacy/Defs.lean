module

public import Silmaril.Logic.Isabelle.Logics.CCL.Defs
public import Silmaril.Logic.Isabelle.Logics.CCL.Observation.Thms
public import Silmaril.Logic.Isabelle.Logics.Computational.Deduction

/-! # CCL.thy object observations, without the auxiliary evaluator -/

@[expose] public section
namespace Silmaril.Logic.Isabelle.Logics.CCL

open Computational

noncomputable def Dvg (t : Term) : FOL.Formula 0 := equal t .bot
noncomputable def Trm (t : Term) : FOL.Formula 0 := (Dvg t).neg

/-- Project out the evaluator rules. Only FOL and the object laws remain. -/
inductive ObjectLaw : Rules where
  | law {p} : Law p → ObjectLaw [] (seq p)

abbrev objectSystem := extend ObjectLaw

def objectInclusion : objectSystem.Hom system where
  f := id
  rule := id
  map_instance r ps j h := by
    rw [List.map_id]
    cases h with
    | fol h => exact .fol h
    | extra h => cases h with | law h => exact .extra (.law h)

theorem Law.object {p} (h : Law p) : Deduces ObjectLaw [] p := fact (.law h)

end Silmaril.Logic.Isabelle.Logics.CCL
