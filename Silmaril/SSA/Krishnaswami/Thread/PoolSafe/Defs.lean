module

public import Silmaril.SSA.Krishnaswami.Thread.PoolFit.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolSafe.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Safety of an open pool (lab-assertions-monad.md 4.6, Lemma 0)

Let a pool fit the part of the environment, and let each thread of it be safe with its part, with
the split determined.  Then no step of the pool is a fault, and after a step of the pool or a move
of the environment each thread is again safe with its part.

* `cell_flip_part`, `cell_sub_fml`, `cell_plain_of_set`: a share of a lock in a part.  The part
  with the share held, or not held, does not depend on which share it is.
* `TAct.fork_inv`, …, `TAct.destroy_inv`: what a node of each kind asks.
* `TAct.running_of`: a node makes no thread of the table running, but the one that it forks.
* `Cfg.stopPost sem σ t`: the postcondition of the thread `t` at `stop`: a part of `Q`, if the thread has the
  run token `run(t, Q)`.  A thread with no run token does not stop.
* `GoodQ M sem Qr D σ g`: the pool fits `g`, and each thread `t` is safe with its part, with the split
  determined, knowing `D`, for `Qr t` at `ret` and for `stopPost` at `stop`.  `Good M sem D σ g`: so for any
  result at `ret`.
* `GoodQ.not_fault`: no thread of a good pool faults.
* `GoodQ.step`, `Good.step`: a step of a thread keeps the pool good, if the names that it makes avoid `D`.
  The pool then knows the names that the thread has learnt.  The postconditions at `ret` grow with the
  names known.  A child of a `fork` is safe for no result, so for `Qr` of its id.
* `GoodQ.move`, `Good.move`: a move of the environment after which the pool fits keeps it good.
* `GoodQ.run`, `Good.run`, `Good.run_not_fault`: so a good pool is safe: no run of it, along any trace,
  has a fault.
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

/-! ## A good pool -/

/-- The postcondition of the thread `t` at `stop`: a part of `Q`, if the thread has the run token
`run(t, Q)`.  For a thread with no run token it is empty: the thread does not stop. -/
def Cfg.stopPost (sem : Fml → Set (Part 𝔸 W Fml)) (σ : Cfg 𝔸 S W Fml X) (t : 𝔸) :
    Finset 𝔸 → Set (Part 𝔸 W Fml) :=
  fun _ => {p | ∃ Q, σ.tok.val t = some Q ∧ p ∈ sem Q}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

/-- The pool `σ` is good beside the part `g` of the environment, knowing `D`, for the postconditions
`Qr` at `ret`: it fits `g`, and each thread `t` is safe with its part, with the split determined, for
`Qr t` at `ret`. -/
structure GoodQ (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (Qr : 𝔸 → Finset 𝔸 → Set (X × Part 𝔸 W Fml)) (D : Finset 𝔸)
    (σ : Cfg 𝔸 S W Fml X) (g : Part 𝔸 W Fml) : Prop where
  /-- the pool fits the part of the environment -/
  fits : Fits sem σ g
  /-- each thread is safe with its part -/
  safe : ∀ t c p, σ.pool.val t = some (c, p) →
    M.SafeD sem (Qr t) (σ.stopPost sem t) D c p

/-- The pool `σ` is good beside the part `g` of the environment, knowing `D`: it fits `g`, and each
thread is safe with its part, with the split determined, for any result at `ret`. -/
abbrev Good (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (D : Finset 𝔸)
    (σ : Cfg 𝔸 S W Fml X) (g : Part 𝔸 W Fml) : Prop :=
  GoodQ M sem (fun _ _ => Set.univ) D σ g

end Pool

end SSA
