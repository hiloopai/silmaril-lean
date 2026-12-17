module

public import Silmaril.SSA.DeterministicThroughBind.Defs

/-! Tree equalities, before quotienting by any pool observations. The second
unfolding already discards the tail. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.DeterministicThroughBind.Lock.Proofs

open Pool

variable {A X Y : Type} [DecidableEq A] [Infinite A] (ℓ : A)

private theorem finish_bind (k : X → Code A Y) :
    Tree.bind (finish A X) k = finish A Y := by
  unfold finish
  rw [Tree.bind_assoc]
  congr 1
  funext b
  unfold Machine.Sched.pick
  split
  · simp only [stopN, Tree.bind_node, Tree.bot_bind]
  · exact Tree.bot_bind k

theorem first_bind (x : X) (k : X → Code A Y) :
    Tree.bind (first ℓ x) k = spawn ℓ (k x) := by
  unfold first spawn
  refine (Tree.bind_node _ _ k).trans ?_
  congr 1
  funext b
  cases b with
  | inl _ => exact Tree.ret_bind _ _
  | inr _ =>
    change Tree.bind (worker ℓ) k = worker ℓ
    simp only [worker, acquireN, releaseN, Tree.bind_node, finish_bind]

private theorem last_round (f : Bool → Code A Unit) :
    Tree.dagF (body ℓ) f true = unlock ℓ () := by
  simp only [Tree.dagF, body, unlock, releaseN, Tree.bind_node, Tree.ret_bind, Sum.elim_inl]

theorem twice (f : Bool → Code A Unit) :
    Tree.dagF (body ℓ) (Tree.dagF (body ℓ) f) false = together ℓ () := by
  change Tree.bind (first ℓ (.inr true)) (Sum.elim Tree.ret (Tree.dagF (body ℓ) f)) = _
  rw [first_bind, Sum.elim_inr, last_round]
  rfl

theorem dagger_eq : Tree.dagger (body ℓ) false = together ℓ () := by
  have fix : Tree.dagger (body ℓ) = Tree.dagF (body ℓ) (Tree.dagger (body ℓ)) :=
    funext (Tree.dagger_fix (body ℓ))
  rw [fix, fix, twice]

end SSA.DeterministicThroughBind.Lock.Proofs
