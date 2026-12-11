module

public import Silmaril.Logic.Lem.Development.Thms

/-! # Import contracts as relations between old and fresh primitive tables -/

@[expose] public section

namespace Silmaril.Logic.Lem.Development

open Core

variable {F G : Fragment}

def join (M : Interpretation F) (v : @Model M.types G) : Interpretation (F.sum G) :=
  ⟨M.types, @Model.sum M.types _ _ M.terms v⟩

abbrev PrimitiveRelation (F G : Fragment) :=
  (M : Interpretation F) → @Model M.types G → Prop

/-- A specification may depend on the previous interpretation, even
when the same declaration has different implementations on different carriers. -/
def primitives (R : PrimitiveRelation F G) : Contract (F.sum G) :=
  ⟨{N | R (N.reduct Hom.left) (N.reduct Hom.right).terms}, ∅⟩

theorem admitted_primitives (R : PrimitiveRelation F G) (M : Interpretation F) (v : @Model M.types G) :
    join M v ∈ (primitives R).admitted ↔ R M v :=
  ⟨And.left, fun h => ⟨h, fun _ hp => hp.elim⟩⟩

/-- Recover both tables without any choice of representatives. -/
theorem join_reduct (N : Interpretation (F.sum G)) :
    join (N.reduct Hom.left) (N.reduct Hom.right).terms = N := by
  apply congrArg (Interpretation.mk N.types)
  funext s c
  cases c <;> rfl

end Silmaril.Logic.Lem.Development
