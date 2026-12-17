module

public import Silmaril.SSA.CASCounterPair.Schedule.Defs
public import Silmaril.Proofs.SSA.CASCounterPair.Ownership
public import Silmaril.SSA.Krishnaswami9BA.Thread.PoolErase.Thms

public section
namespace SSA.CASCounterPair.Proofs

open Nom RAV
open Atomic hiding IFml
open CASUse
variable {A : Type}

theorem start : program A =
    Tree.node ⟨.inl (.inr .allocAt), Val.num 0⟩ (fun l => Tree.forget (contend l)) := by
  unfold program client opA Tree.op
  erw [Tree.bind_node, Tree.forget_node]
  congr 1
  funext l
  erw [Tree.ret_bind]
  rfl

theorem fork (l : A) : Tree.forget (contend l) =
    Tree.node (R := (thrSig A (Atomic.asig A)).R) ⟨.inr .fork, .unit⟩
      (Sum.elim (fun a => attempt l a .parent (.num 0)) (fun _ => attempt l l .child (.num 0))) := by
  unfold contend
  erw [Tree.forget_node]
  congr 1
  funext b
  cases b with
  | inl a =>
    change Tree.forget (Tree.bind (incr _ l) (collect a)) = attempt l a .parent (.num 0)
    rw [Tree.forget_bind, attempt]
    congr 1
    funext x
    unfold collect joinOp Tree.op
    erw [Tree.bind_node, Tree.forget_node]
    unfold finish
    congr 1
    funext u
    erw [Tree.ret_bind, Tree.forget_ret]
  | inr u =>
    change Tree.forget (Tree.bind (incr _ l) _) = attempt l l .child (.num 0)
    rw [Tree.forget_bind, attempt]
    congr 1
    funext x
    unfold stopT
    erw [Tree.forget_node]
    unfold finish
    congr 1
    funext e
    exact PEmpty.elim e

theorem round (l a : A) (i : Side) (x : Val A) :
    attempt l a i x = Tree.node (R := (thrSig A (Atomic.asig A)).R)
      ⟨.inl (.inr .cas), (l, x, vsucc x)⟩ (Sum.elim (attempt l a i) fun _ => finish a i x) := by
  unfold attempt
  rw [Tree.dagger_fix]
  unfold incrBody opA Tree.op
  erw [Tree.bind_node, Tree.bind_node, Tree.forget_node, Tree.bind_node]
  congr 1
  funext b
  erw [Tree.ret_bind, incrCont, Tree.ret_bind]
  cases b with
  | inl y => rfl
  | inr u =>
    change Tree.bind (Tree.forget (Tree.ret x : Annotated A)) _ = _
    rw [Tree.forget_ret, Tree.ret_bind]
    rfl

variable [DecidableEq A] [Infinite A]

omit [Infinite A] in
theorem supported : HasSupp (program A) := ⟨∅, closed⟩

theorem fork_supp (l : A) : HasSupp (Tree.forget (contend l)) := by
  have h := supported (A := A)
  rw [start] at h
  exact hasSupp_sub h l

theorem slot_supp (l a : A) (i : Side) (s : Slot) : HasSupp (s.code l a i) := by
  have h := fork_supp l
  rw [fork] at h
  have h₀ : HasSupp (attempt l a i (.num 0)) := by
    cases i with
    | parent => exact hasSupp_sub h (.inl a)
    | child => exact hasSupp_sub h (.inr .unit)
  rw [round] at h₀
  have hx (k : ℕ) : HasSupp (attempt l a i (.num k)) := hasSupp_sub h₀ (.inl (.num k))
  cases s with
  | trying k => exact hx k
  | finished k =>
    have hk := hx k
    rw [round] at hk
    exact hasSupp_sub hk (.inr .unit)

end SSA.CASCounterPair.Proofs
