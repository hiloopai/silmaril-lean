module

public import Silmaril.Logic.Lem.Development.Primitives.Thms
public import Silmaril.Logic.Lem.ToHOL.Recursive.Thms
public import Silmaril.Logic.Lem.Recursion.Thms

/-! # Semantic admission of recursive implementations -/

@[expose] public section

namespace Silmaril.Logic.Lem.Development

open Core Recursion

variable {n k : Nat} {F : Fragment} {S : Recursion.Signature n k} (g : Group F S)

/-- Require the actual table to solve the linked clauses. -/
def solutions : PrimitiveRelation F S.fragment :=
  fun M v => g.Valid (join M v).terms

theorem solutions_iff (M : Interpretation F) (v : @Model M.types S.fragment) :
    letI := M.types
    solutions g M v ↔ ∀ e ∈ Lem.ToHOL.Recursive.equations g,
      Lem.ToHOL.family.holds ⟨M.types, (M.terms.sum v).sum builtinModel⟩ e :=
  (Lem.ToHOL.Recursive.equations_iff g _).symm

/-- Termination of the group in this old model forces a unique fresh table. -/
theorem solutions_unique (M : Interpretation F) (h : ∀ δ, g.Total M.terms δ) :
    ∃! v, solutions g M v := by
  let _ := M.types
  refine ⟨(g.extend M.terms h).reduct Hom.right, g.extend_valid M.terms h, fun v hv => ?_⟩
  exact congrArg (Model.reduct Hom.right) (g.extend_unique (M.terms.sum v) M.terms h rfl hv)

theorem recursive_expansion (C : Contract F) (M : Interpretation F) (hm : M ∈ C.admitted)
    (h : ∀ δ, g.Total M.terms δ) :
    ∃! N ∈ (C.extend Hom.left (primitives (solutions g))).admitted, N.reduct Hom.left = M :=
  primitives_unique C (solutions g) M hm (solutions_unique g M h)

/-- A structural check provides an executable witness over every admitted
import. No evaluation bound or termination premise remains. -/
theorem checked_admitted (h : g.structural = true) (C : Contract F)
    (M : Interpretation F) (hm : M ∈ C.admitted) :
    (⟨M.types, g.checkedExtend h M.terms⟩ : Interpretation _) ∈
      (C.extend Hom.left (primitives (solutions g))).admitted := by
  rw [Contract.admitted_extend]
  exact ⟨hm, g.checkedExtend_valid h M.terms, fun _ hp => hp.elim⟩

end Silmaril.Logic.Lem.Development
