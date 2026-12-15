module

public import Silmaril.SSA.Krishnaswami.Thread.PoolBridgeNode.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolBridgeTEq.Thms
public import Silmaril.SSA.Krishnaswami.Thread.TEqLaws.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolBridgeUnfold.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# `≤` is closed under one unfolding of `≈_T`
(notes/concurrent/proofs-pools.md (P7), "A tree with nodes")

* `RunLe E G u v`: what the state `u` of a pool beside `E` shows, the state `v` shows, renamed by a
  permutation that fixes `G`.  It is transitive, and holds from a state to a state that comes to it
  (`RunLe.of_reach`), to the state renamed with other names known (`RunLe.catch`), and between two
  pools in the order of pools (`PoolLe.runLe`).
* `seg_keeps`: along the first segment of a thread its token stays, and it may stop as before.
* `TEqF.at_end`: let `c` and `c'` be in one unfolding of `≈_T` over a relation `R` that is inside
  `≤`.  Where the pool of `c` is at an end of its first segment, the pool of `c'` shows what it
  shows from there.
* `TEqF.le`: **then `c ≤ c'`.**

At the end of the first segment the pool of `c'` comes, renamed, to the same pool with its thread
at a related end (`end_rel`).  If the end is an exit the two pools are the same.  If it is a thread
node, the continuations are related by `R` at what the clause of the node gives; so the node of `c`
is below the node of `c'` ((P4) at a thread node, `LeS.thr`), and (P3) at the pool of the end
(`LeS.poolLe`) gives the rest.  Both ends are safe (`SafeD.aexits`), and the pool of the end is good.

`≈_T` is the greatest relation closed under the unfolding, and `≤` is closed under it: so this
gives `≤` for trees related through finitely many unfoldings, not for `≈_T` itself.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

/-! ## What a state shows, renamed -/

/-- What the state `u` of a pool beside `E` shows, the state `v` shows, renamed by a permutation
that fixes `G`: the states of `E` that a run comes to, with the pool where it has no thread; those
at which a run diverges; and the infinite runs. -/
structure RunLe (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml X)
    [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸) (u v : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q) :
    Prop where
  /-- a finite run -/
  reach : ∀ u', (sys M sem E).Reach u u' → ∃ (π : FinPerm 𝔸) (v' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q),
    (∀ a ∈ G, π a = a) ∧ (sys M sem E).Reach v v' ∧ v'.2.2 = π • u'.2.2 ∧
      (u'.2.1.pool.dom = ∅ → v'.2.1 = π • u'.2.1)
  /-- a divergence -/
  div : ∀ u', (sys M sem E).Reach u u' → (sys M sem E).Div u' →
    ∃ (π : FinPerm 𝔸) (v' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q),
      (∀ a ∈ G, π a = a) ∧ (sys M sem E).Reach v v' ∧ v'.2.2 = π • u'.2.2 ∧ (sys M sem E).Div v'
  /-- an infinite run -/
  inf : (sys M sem E).Inf u → (sys M sem E).Inf v

end Pool

end SSA
