module

public import Silmaril.SSA.CASCounterTermination.Defs

/-! Unfold Neel Krishnaswami's actual dagger, keeping both CAS continuations. -/

@[expose] public section
namespace SSA.CASCounterTermination.Proofs

open Nom RAV Atomic
variable {A : Type}

abbrev Code (A : Type) := Tree (thrSig A (Atomic.asig A)).R (Val A)

noncomputable def loop (l : A) (x : Val A) : Code A :=
  Tree.forget (Tree.dagger (incrBody (CASUse.IFml A) l) x)

noncomputable def first (l : A) (x : Val A) : Code A :=
  Tree.bind (loop l x) fun _ => loop l (.num 0)

theorem start_eq : program A =
    Tree.node (R := (thrSig A (Atomic.asig A)).R) ⟨.inl (.inr .allocAt), Val.num 0⟩
      (fun l => first l (.num 0)) := by
  unfold program counterUse opA Tree.op
  erw [Tree.bind_node, Tree.forget_node]
  congr 1
  funext l
  erw [Tree.ret_bind, Tree.forget_bind]
  rfl

theorem loop_eq (l : A) (x : Val A) :
    loop l x = Tree.node (R := (thrSig A (Atomic.asig A)).R) ⟨.inl (.inr .cas), (l, x, vsucc x)⟩
      (Sum.elim (loop l) fun _ => Tree.ret x) := by
  unfold loop
  rw [Tree.dagger_fix]
  unfold incrBody opA Tree.op
  erw [Tree.bind_node, Tree.bind_node, Tree.forget_node]
  congr 1
  funext b
  erw [Tree.ret_bind, incrCont, Tree.ret_bind]
  cases b with
  | inl y => rfl
  | inr u => exact Tree.forget_ret x

theorem first_eq (l : A) (x : Val A) :
    first l x = Tree.node (R := (thrSig A (Atomic.asig A)).R) ⟨.inl (.inr .cas), (l, x, vsucc x)⟩
      (Sum.elim (first l) fun _ => loop l (.num 0)) := by
  erw [first, loop_eq, Tree.bind_node]
  congr 1
  funext b
  cases b with
  | inl y => rfl
  | inr u => exact Tree.ret_bind ..

variable [DecidableEq A]

theorem closed : Supports (↑(∅ : Finset A) : Set A) (program A) := by
  apply Tree.forget_supports
  intro π _
  unfold counterUse
  let d := fun l : A => Tree.bind (incr (CASUse.IFml A) l) (fun _ => incr (CASUse.IFml A) l)
  have hd : ∀ l, π • d l = d (π • l) := by
    intro l
    unfold d
    rw [smul_seq, smul_incr]
    rfl
  exact (smul_bind_of π hd).trans (congrArg (fun p => Tree.bind p d) (smul_opA π _ _))

theorem supported : HasSupp (program A) := ⟨∅, closed⟩

end SSA.CASCounterTermination.Proofs
