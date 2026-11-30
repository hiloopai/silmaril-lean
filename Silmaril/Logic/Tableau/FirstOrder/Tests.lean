module

import Silmaril.Logic.Tableau.FirstOrder.Thms
import Silmaril.Logic.FirstOrder.Variables.Thms

/-! # Checked local first-order tableau refutations -/

namespace Silmaril.Logic.Tableau.FirstOrder.Tests

open Silmaril.Logic.Institution.Examples
open Silmaril.Logic.FirstOrder.Variables

private inductive ExampleSort
  | left
  | right

private def arity : Fin 2 → ExampleSort := Fin.cases .left fun _ => .right

private inductive Relation : (n : Nat) → (Fin n → ExampleSort) → Type
  | pair : Relation 2 arity

private def sig : FOL.Signature where
  S := ExampleSort
  Op := fun _ _ _ => Empty
  Rel := Relation

private def pair {k : Nat} {Γ : Fin k → sig.S}
    (x : EQ.Term sig.toSignature Γ .left) (y : EQ.Term sig.toSignature Γ .right) :
    FOL.Formula sig Γ :=
  .rel Relation.pair (Fin.cases x fun _ => y)

private theorem rename_pair {k l : Nat} {Γ : Fin k → sig.S} {Δ : Fin l → sig.S}
    (f : Fin k → Fin l) (h : ∀ i, Δ (f i) = Γ i)
    (x : EQ.Term sig.toSignature Γ .left) (y : EQ.Term sig.toSignature Γ .right) :
    rename f h (pair x y) = pair (termRename f h x) (termRename f h y) := by
  refine congrArg (FOL.Formula.rel (Sg := sig) (Γ := Δ) Relation.pair) ?_
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

private abbrev ctx : Fin 0 → sig.S := emptyContext
private abbrev xCtx : Fin 1 → sig.S := Fin.cases ExampleSort.left ctx
private abbrev yxCtx : Fin 2 → sig.S := Fin.cases ExampleSort.right xCtx

private def premiseBody : FOL.Formula sig xCtx :=
  .all (consTail ExampleSort.right xCtx) (pair (.var 1) (.var 0))

private def premise : FOL.Formula sig ctx := existsFormula ExampleSort.left premiseBody

private def conclusion : FOL.Formula sig ctx :=
  .all (consTail ExampleSort.right ctx) (existsFormula ExampleSort.left (pair (.var 0) (.var 1)))

private def negativeBody : FOL.Formula sig yxCtx :=
  existsFormula ExampleSort.left (pair (.var 0) (.var 1))

private def positiveAtom : FOL.Formula sig (Fin.cases ExampleSort.right yxCtx) :=
  pair (.var 2) (.var 0)

private def negativeAtom : FOL.Formula sig (Fin.cases ExampleSort.left yxCtx) :=
  pair (.var 0) (.var 1)

private theorem same_instance :
    instantiate (consTail ExampleSort.right yxCtx) positiveAtom (.var 0) =
      instantiate (consTail ExampleSort.left yxCtx) negativeAtom (.var 1) := by
  refine congrArg (FOL.Formula.rel (Sg := sig) (Γ := yxCtx) Relation.pair) ?_
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

-- Open the true existential first (x), then the false universal (y).
-- Reuse the two coordinates as gamma terms for the remaining quantifiers.
private theorem refutation : (Branch.ofEntailment [premise] conclusion).Unsatisfiable := by
  refine (Expansion.deltaExists (body := premiseBody) ?_).refute ?_
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  refine (Expansion.deltaAll (tail := consTail ExampleSort.right xCtx)
    (body := negativeBody) ?_).refute ?_
  · refine List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, List.mem_cons_self, ?_⟩)
    simp only [conclusion, rename, existsFormula, negativeBody]
    congr 5
    exact rename_pair _ _ _ _
  refine (Expansion.gammaAll (tail := consTail ExampleSort.right yxCtx)
    (body := positiveAtom) (.var 0) ?_).refute ?_
  · refine List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, List.mem_cons_self, ?_⟩)
    simp only [premiseBody, rename, positiveAtom]
    congr 2
    exact rename_pair _ _ _ _
  refine (Expansion.gammaExists (body := negativeAtom) (.var 1) ?_).refute ?_
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  exact Branch.clash (List.mem_cons_of_mem _ List.mem_cons_self)
    (List.mem_cons.mpr (Or.inl (congrArg (fun p => SignedFormula.mk p false) same_instance)))

/-- The signed refutation proves `(∃ x. ∀ y. R x y) ⊨ (∀ y. ∃ x. R x y)`. -/
theorem quantified_entailment :
    (FOL.room sig).Entails {p | p ∈ [FOL.Sentence.mk ctx premise]} ⟨ctx, conclusion⟩ :=
  (Branch.unsatisfiable_ofEntailment_iff [premise] conclusion).mp refutation

private def boolModel : FOL.Structure sig where
  carrier _ := Bool
  op := fun o _ => nomatch o
  rel := fun _ _ => False

private def unequal : FOL.Formula sig (Fin.cases ExampleSort.left xCtx) :=
  .not (.eq (.var 0) (.var 1))

private def witnessBranch : Branch xCtx := [⟨existsFormula ExampleSort.left unequal, true⟩]

-- In Bool, ∃x. x ≠ z holds at z = false. Reusing z as the witness adds z ≠ z
-- and closes a satisfiable branch.
theorem reusing_variable_is_unsound :
    witnessBranch.Holds boolModel (fun _ => false) ∧
      Branch.Unsatisfiable
        (⟨instantiate (consTail ExampleSort.left xCtx) unequal (.var 0), true⟩ :: witnessBranch) := by
  constructor
  · intro f hf
    simp only [witnessBranch, List.mem_singleton] at hf
    subst f
    refine (exists_holds boolModel ExampleSort.left unequal (fun _ => false)).mpr ⟨true, ?_⟩
    change (true : Bool) ≠ false
    decide
  · intro M a h
    exact h _ List.mem_cons_self rfl

#print axioms holds_substitute
#print axioms holds_instantiate
#print axioms Branch.weaken_holds
#print axioms Expansion.sound
#print axioms Expansion.refute
#print axioms Branch.clash
#print axioms Branch.unsatisfiable_ofEntailment_iff
#print axioms quantified_entailment
#print axioms reusing_variable_is_unsound

end Silmaril.Logic.Tableau.FirstOrder.Tests
