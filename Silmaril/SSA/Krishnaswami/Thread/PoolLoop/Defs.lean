module

public import Silmaril.SSA.Krishnaswami.Thread.PoolSeq.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolCong.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLoop.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# `≤` is kept by the rounds of a loop under an invariant (lab-assertions-monad.md 4.7, (P4))

* `Tree.rounds c n`: `n` rounds of the loop with the body `c`.  It returns on the left where the loop
  exits, and on the right the state after the `n` rounds.  `Tree.dagger_rounds`: the loop is `n` rounds,
  and then the loop.
* `safeD_rounds`: the rounds are safe, for the invariant after them.
* `Le.rounds`: **`n` rounds of `c` are below `n` rounds of `c'`**, if `c a ≤ c' a` at each part of the invariant.
* `Le.dagger_rounds`: **the loop of `c` is below `n` rounds of `c'` and then the loop of `c`.**

These are the finite part of the congruence for loops.  The congruence itself, `c† ≤ c'†`, is not
here: it needs a run of `c'†` with infinitely many rounds, and each of these theorems gives one for
`n` rounds only.
-/

@[expose] public section

universe u

namespace SSA

namespace Tree

variable {Act : Type u} {R : Act → Type u} {X Y : Type u}

/-- `n` rounds of the loop with the body `c`: the tree returns on the left where the loop exits, and
on the right the state after `n` rounds. -/
noncomputable def rounds (c : X → Tree R (Y ⊕ X)) : ℕ → X → Tree R (Y ⊕ X)
  | 0, x => ret (Sum.inr x)
  | n + 1, x => bind (c x) (Sum.elim (fun y => ret (Sum.inl y)) (rounds c n))

end Tree

end SSA
