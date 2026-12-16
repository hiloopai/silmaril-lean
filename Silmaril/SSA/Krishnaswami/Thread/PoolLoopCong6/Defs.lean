module

public import Silmaril.SSA.Krishnaswami.Thread.PoolLoopCong5.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLoopCong6.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The congruence of `≤` for loops ((P4), loops)

`Le.dagger`: under an invariant `J`, if the bodies `c a` and `c' a` are safe from each part of `J`, for `J`
again where they do not exit, and `c a ≤ c' a` at each part of `J`, then `c† a ≤ c'† a` at each part of
`J`.  `Equiv.dagger`: the same for `≃`.

The finite clauses are `showsFin_dagger` (`PoolLoopCong`), the infinite traces are `infs_dagger`
(`PoolLoopCong5`).  This file has the divergences (`divAt_dagger`).

A divergence at a state `q'` of `E` is a run to `q'` and then steps for ever, or a thread at `⊥`.  As for
sequencing, `E` is made to halt at `q'` (`Env.halt`), and the claim is about an environment with no marked
move and a set `F` of states with no move (`divF_dagger`): if the pool of `c† a` comes to a state in `F` and
then diverges, so does the pool of `c'† a`.  The proof goes by stages between the pools whose thread is
about to start a round (`bdry_div_stage`).  The gate of the environment beside the rounds is shut until a
state in `F`, so the first stage ends in `F`; from then the gate is open, and each stage must make a
step of the pool of `c'†`.  It does, if the rounds of `c'` that the stage takes are not a result on the
right: a run of the first pool in which the thread comes to a result on the right from a tree that
is not one has a step that is not a return, and that is a step of the pool that goes on
(`Sys.WSim.reach_step`, `NoRight`).  The rounds of `c'` are not a result on the right, past those that
do nothing, unless the loop of `c'` is `⊥` (`Tree.rounds_ne_ret_inr`), and then the pool is at `⊥`.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A X Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A]
  [Nominal 𝔸 X] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}

/-- The thread `t` has no result on the right, as a thread at `ret` or in the outbox, and its id is
known. -/
def NoRight {Q : Type u} (t : 𝔸) (v : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × Q) : Prop :=
  t ∈ v.1 ∧ (∀ a p, v.2.1.pool.val t ≠ some (Tree.ret (Sum.inr a), p)) ∧
    ∀ a p, v.2.1.out.val t ≠ some (Sum.inr a, p)

/-! ## An environment with no marked move, and with states that have no move -/

section Stuck

variable {E : Env 𝔸 W Fml Y} {F : E.Q → Prop}

/-- The pool comes to a state in `F`, and then steps for ever, or has a thread at `⊥`. -/
def DivF (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml Y)
    (F : E.Q → Prop) (u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q) : Prop :=
  ∃ u₁, (sys M sem E).Reach u u₁ ∧ F u₁.2.2 ∧ (sys M sem E).Div u₁

variable {d : Y ⊕ A → Tree (thrSigF 𝔸 Fml S).R Y}

/-- From `v`, the two pools come to a state of `E` in `F`, and then step for ever, or have a thread at
`⊥`. -/
def FutJ (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml Y)
    (d : Y ⊕ A → Tree (thrSigF 𝔸 Fml S).R Y) (F : E.Q → Prop)
    (v : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q)) : Prop :=
  ∃ e, (W3r M sem E d).joined.Reach v e ∧ F e.2.2.2.2 ∧ (W3r M sem E d).joined.Div e

end Stuck

end Pool

end SSA
