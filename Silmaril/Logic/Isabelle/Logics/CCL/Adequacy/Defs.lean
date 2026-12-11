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
  | collection {k} {p : FOL.Formula k} : Collection p → ObjectLaw [] (seq p)

private theorem toExtra {ps j} (h : ObjectLaw ps j) : Extra ps j := by
  cases h with
  | law h => exact .law h
  | collection h => exact .collection h

abbrev objectSystem := extend ObjectLaw

def objectInclusion : objectSystem.Hom system where
  f := id
  rule := id
  map_instance r ps j h := by
    rw [List.map_id]
    rcases h with h | h
    · exact .fol h
    · exact .extra (toExtra h)

theorem Law.object {p} (h : Law p) : Deduces ObjectLaw [] p := fact (.law h)

theorem Collection.object {k} {p : FOL.Formula k} {Γ} (h : Collection p) : Deduces ObjectLaw Γ p :=
  Deduces.weaken (List.nil_subset Γ) (fact (.collection h))

end Silmaril.Logic.Isabelle.Logics.CCL
