module

public import Silmaril.SSA.CASWinners.Flip.Defs

public section
namespace SSA.CASWinners.Flip.Proofs

open Nom RAV
variable {A X : Type} [DecidableEq A] [Nominal A X] {out : Val A → X}

-- Erased-signature version of Krishnaswami's Atomic.smul_node_of.
private theorem node (π : FinPerm A) (k : (thrSig A (Atomic.asig A)).Kind)
    {v v' : (thrSig A (Atomic.asig A)).Arg k}
    {κ κ' : (thrSig A (Atomic.asig A)).Ret k → Program A X}
    (hv : π • v = v') (h : ∀ r, π • κ r = κ' (π • r)) :
    π • Tree.node (R := (thrSig A (Atomic.asig A)).R) ⟨k, v⟩ κ =
      Tree.node (R := (thrSig A (Atomic.asig A)).R) ⟨k, v'⟩ κ' := by
  subst v'
  have e : (fun r => π • κ (π⁻¹ • r)) = κ' := funext fun r => by rw [h, smul_inv_smul]
  rw [← e]
  exact Tree.smul_node π (⟨k, v⟩ : (thrSig A (Atomic.asig A)).Act) κ

private theorem child_perm (π : FinPerm A) (l : A) (d : Val A) :
    π • child (X := X) l d = child (π l) (π • d) :=
  node π (.inl (.inr .cas)) rfl fun _ => node π (.inr .stop) rfl fun r => r.elim

private theorem collect_perm (π : FinPerm A) (he : ∀ x, π • out x = out (π • x)) (l a b : A) :
    π • collect out l a b = collect out (π l) (π a) (π b) :=
  node π (.inr .join) rfl fun _ => node π (.inr .join) rfl fun _ =>
    node π (.inl (.inr .unshare)) rfl fun w => node π (.inl (.inl Std.SEOpD16.free)) rfl fun _ =>
      (Tree.smul_ret π _).trans (congrArg Tree.ret (he w))

theorem supported (he : ∀ (π : FinPerm A) x, π • out x = out (π • x)) :
    HasSupp (program out) := by
  refine ⟨∅, fun π _ => node π (.inl (.inr .allocAt)) rfl fun l => ?_⟩
  refine node π (.inr .fork) rfl fun r => ?_
  cases r with
  | inr _ => exact child_perm π l (.num 1)
  | inl a =>
    refine node π (.inr .fork) rfl fun s => ?_
    cases s with
    | inr _ => exact child_perm π l (.num 2)
    | inl b => exact collect_perm π (he π) l a b

end SSA.CASWinners.Flip.Proofs
