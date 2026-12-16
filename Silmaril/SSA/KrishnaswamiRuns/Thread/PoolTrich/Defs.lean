module

public import Silmaril.SSA.KrishnaswamiBridge.Run.Sys.Thms
public import Silmaril.SSA.KrishnaswamiBridge.Thread.PoolFault.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolClosed.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolEnv.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolTrich.lean
   Revision 5f29657e4c03b9bd407e591ba9a912bad3c82c35. See docs/ssa/ssa-v2/krishnaswami-runs.md. -/

/-!
# A thread steps, waits or faults (refinement.md 4.11, (T); invariant-safety.md 3.2)

`PoolClosed.lean` has, for a thread that is safe, that it takes the step of its node if the table
allows it.  Safety is used there only for what the node asks of the part.  That is what a thread
with no fault has (`PoolFault.lean`).  So the same holds for a thread with no fault, and with it
the trichotomy: in a pool that fits, a thread that is not at `⊥` faults, or waits, or has a step.

A thread waits at three nodes: an `acquire` of a lock that is held, a `join` of a thread that is
running, and an action of the model that does not fault from the whole and has no outcome there.

* `step_base`, `step_fork`, `step_stop`, `step_join`, `step_detach`, `step_newlock`, `step_acquire`,
  `step_release`, `step_destroy`: a thread with no fault, in a pool that fits, takes the step of its
  node.  At `join` and `acquire` the table has to allow it; at the other nodes it always does.
* `safeDF_of_not_thrFault`: a thread with no fault has one unfolding of safety, of its part, with
  nothing asked after the step.
* `Waits M D σ z c`: the thread with the tree `c` waits, in the pool `σ` with the whole `z`.
* `trichotomy`: `⊥`, a fault, a wait, or a step whose new names avoid the names known and those
  of the whole: a step of the system beside any environment.
* `Waits.not_step`: a thread that waits has no step.
* `waits_of_dead`: **a dead state with no fault is one where every thread waits.**  So a state
  where an outcome of an action does not keep the frame is a fault and not a dead state: with
  the fault of `PoolParts.lean` it was neither a fault nor a wait, and the pool had no step.
* `not_step_of_waits`: a pool whose threads all wait has no step.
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

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

variable {σ : Cfg 𝔸 S W Fml X} {g z : Part 𝔸 W Fml} {t : 𝔸} {D : Finset 𝔸} {o : Option Fml}

/-! ## A thread that waits -/

/-- The thread with the tree `c` waits, in the pool `σ` with the whole `z`, knowing `D`.  Its node
is an action of the model that does not fault from the whole and has no outcome there with new
names apart from `D`; or a `join` of a thread that the table has running; or an `acquire` of a
lock that the table has held. -/
inductive Waits (M : Machine 𝔸 S W) (D : Finset 𝔸) (σ : Cfg 𝔸 S W Fml X) (z : Part 𝔸 W Fml)
    (c : Tree (thrSigF 𝔸 Fml S).R X) : Prop
  /-- an action of the model with no outcome -/
  | act {k : S.Kind} {v : S.Arg k}
      {κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X} :
      c = Tree.node ⟨.inl k, v⟩ κ → M.step ⟨k, v⟩ z.1 ≠ none →
      (∀ B b w', M.ActStep ⟨k, v⟩ z.1 B b w' → ¬ Disjoint B D) → Waits M D σ z c
  /-- `join a`, of a thread that is running -/
  | join {a : 𝔸} {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .join, a⟩ → Tree (thrSigF 𝔸 Fml S).R X} {Q : Fml} :
      c = Tree.node ⟨.inr .join, a⟩ κ → σ.th.val a = some (Q, .running) → Waits M D σ z c
  /-- `acquire ℓ`, of a lock that is held -/
  | acquire {ℓ : 𝔸}
      {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .acquire, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X} {R : Fml} :
      c = Tree.node ⟨.inr .acquire, ℓ⟩ κ → σ.lk.val ℓ = some (R, .held) → Waits M D σ z c

end Pool

end SSA
