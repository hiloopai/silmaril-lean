module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolSloppyNames.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolFrameRun.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolSloppyAbsorb.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

/-!
# The pool with exchanges: a link in front of the exchanges of a thread

A pool with exchanges in which a thread `s` at a thread node has the tree `e` is simulated by the
pool in which `s` has a tree `e'` with a chain of `≈_T` to `e`: the other threads step as before,
and where `s` exchanges `e` for a tree and steps, in the second pool `s` exchanges `e'` for that
tree, with the chain in front, and makes the same step.  From there the two pools are the same.

* `Step.setTree`: a step of a thread is its step in the pool with another tree for another thread.
* `Pend`: the two states.
* `absorb_sim`: the simulation.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}

/-- The pool `τ` is the pool `σ` with another tree for the thread `s`. -/
def RTree (s : 𝔸) (e e' : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml)
    (τ σ : Cfg 𝔸 S W Fml X) : Prop :=
  τ = σ.setThr s e' p ∧ σ.pool.val s = some (e, p)

section Absorb

variable {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}

variable (M sem E) in
/-- A state of the pool with exchanges in which the thread `s`, at a thread node, has the tree
`e`, and the state in which it has a tree `e'` at a thread node with a chain to `e`.  The names of
`s` in the second support the chain, and `e` is safe knowing them.  The threads have more names
in the second. -/
inductive Pend : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.ghost.Q →
    Finset 𝔸 × Cfg 𝔸 S W Fml X × E.ghost.Q → Prop
  | mk {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {b : Option ℕ} {K K' : KMap 𝔸} {q : E.Q} {s : 𝔸}
      {e e' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} :
      s ∈ D → σ.pool.val s = some (e, p) → IsThr e → IsThr e' →
      Chain M sem (σ.stopPost sem s) (K'.get s) p e' e →
      M.SafeDRev sem (fun _ => Set.univ) (σ.stopPost sem s) (K'.get s) e p →
      (∀ t, K.get t ⊆ K'.get t) →
      Pend (D, σ, (b, K, q)) (D, σ.setThr s e' p, (b, K', q))

end Absorb

end Pool

end SSA
