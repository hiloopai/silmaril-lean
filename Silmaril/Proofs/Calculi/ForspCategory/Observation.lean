module

public import Silmaril.Calculi.ForspCategory.Observation.Defs

public section
namespace Silmaril.Calculi.ForspCategory.Proofs

open CategoryTheory Forsp Elgot

variable {S D P W : Type} [DecidableEq S] (rules : Rules S W) (spec : PrimSpec S D P W)
variable (f : Program rules.quote D P)

theorem treeRelation :
    (treeRelations spec).map ((ForspElgot.openTree rules).semantics.map f.arrow) = relation (denote rules spec f) := by
  apply RelCat.Hom.ext
  apply Set.ext
  rintro ⟨x, y⟩
  cases x with
  | ok st =>
    change ForspITree.Returns spec ((ForspElgot.openTree rules).semantics.map f.arrow (.ok st)) y ↔ _
    rw [openTree_ok]
    exact ForspITree.returns_iff.trans (denote_iff_runs rules spec f st y).symm
  | error e => exact ForspITree.returns_ret.trans eq_comm

theorem setRelation :
    setRelations.map ((ForspElgot.Interpretation.mk (A := Carriers.lists S D P W)
      rules (ForspElgot.relational spec)).semantics.map f.arrow) = relation (denote rules spec f) :=
  RelCat.Hom.ext _ _ (Set.ext fun ⟨x, y⟩ => ForspElgot.Interpretation.relational_arrow rules spec f x y)

end Silmaril.Calculi.ForspCategory.Proofs
