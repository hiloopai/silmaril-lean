module

public import Mathlib.Computability.RE

@[expose] public section

namespace Silmaril.Computability.Complexity

/-! A finite indexed product of stack lists with Mathlib's native vector
encoding. This is the computable common representation for dependent stackData.
-/

abbrev StackProduct (stackCount : Nat) := List.Vector (List Nat) stackCount

def stackLookup {stackCount : Nat} (stackData : StackProduct stackCount)
    (stack : Fin stackCount) : List Nat := stackData.get stack

theorem stackLookup_computable {stackCount : Nat} :
    Computable (fun p : StackProduct stackCount × Fin stackCount =>
      stackLookup p.1 p.2) := by
  simpa [stackLookup] using Computable.vector_get.comp Computable.fst Computable.snd

def stackUpdate {stackCount : Nat} (stackData : StackProduct stackCount)
    (stack : Fin stackCount) (contents : List Nat) : StackProduct stackCount :=
  List.Vector.ofFn fun k => if k = stack then contents else stackData.get k

theorem stackUpdate_same {stackCount : Nat} (stackData : StackProduct stackCount)
    (stack : Fin stackCount) (contents : List Nat) :
    (stackUpdate stackData stack contents).get stack = contents := by
  simp [stackUpdate]

theorem stackUpdate_other {stackCount : Nat} (stackData : StackProduct stackCount)
    {stack k : Fin stackCount} (different : k ≠ stack) (contents : List Nat) :
    (stackUpdate stackData stack contents).get k = stackData.get k := by
  simp [stackUpdate, different]

theorem stackUpdate_computable {stackCount : Nat} :
    Computable (fun p : StackProduct stackCount × Fin stackCount × List Nat =>
      stackUpdate p.1 p.2.1 p.2.2) := by
  apply Computable.vector_ofFn
  intro k
  have h : Computable (fun p : StackProduct stackCount × (Fin stackCount × List Nat) =>
      bif decide (k = p.2.1) then p.2.2 else p.1.get k) := by
    apply Computable.cond
    · exact Primrec.eq.decide.to_comp.comp (Computable.const k)
        (Computable.fst.comp Computable.snd)
    · exact Computable.snd.comp Computable.snd
    · exact Computable.vector_get.comp Computable.fst (Computable.const k)
  simpa [Bool.cond_decide] using h

end Silmaril.Computability.Complexity
