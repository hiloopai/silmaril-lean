module

public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolSafe.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolFault.lean
   Revision e62cbca451533ba53a47f62ce5b214cf3ce59a7f. See docs/ssa/ssa-v2/krishnaswami-bridge.md. -/

/-!
# The fault of a thread, said of its part (invariant-safety.md 3.2; plan §9, decision 67)

`Fault M sem σ g` (`PoolParts.lean`) says of an action that it faults from the whole.  For a pool
whose threads are each safe that is enough.  For validity on runs it is not: a thread that reads
the part of another thread has no fault in that sense, and one thread replaced by an equal one
then changes what the pool shows (refinement.md 4.11).  Here the fault of an action is local.  A
thread at an action faults if, for some frame of its part, the action faults from the part with
the frame, or has an outcome that does not keep the frame.  That is the first half of the clause
`base` of safety (`SafeDF.base`), without the continuation.

Every case is then of one thread: its tree, its part, and at `stop` its run token.  `Fault` stays
as it is; no statement that names it changes.

* `ThrFault M sem D c p o`: the thread with the tree `c`, the part `p` and the run token `o` faults,
  knowing `D`.  The names known are there for the names that an outcome makes: they avoid `D`.
* `LFault M sem D σ`: a thread of the pool faults.
* `ThrFault.mono`, `LFault.mono`: knowing more, there are fewer faults.
* `Fault.lfault`: a fault of `PoolParts.lean` is one.  For an action that faults from the whole, the
  frame is the rest of the pool.
* `not_thrFault_act`, …, `not_thrFault_destroy`: what a thread with no fault has at each node.  It
  is what safety, unfolded, gives of the part, and nothing of the continuation.
* `ThrFault.of_step_none`, `not_thrFault_step`: an action that faults from the part alone is a
  fault.
* `not_thrFault_iff_step`: for an action with the frame property (`PersAct`) whose names are
  known, there is no more: the thread faults exactly if the action faults from its part alone.
* `SafeD.not_thrFault`, `GoodQ.not_lfault`, `Good.run_not_lfault`: a safe thread does not fault,
  and no thread of a good pool does, at any state of a run.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

/-! ## The fault of a thread -/

/-- The thread with the tree `c`, the part `p` and the run token `o` faults, knowing `D`: what its
node asks of its part is not so.  At an action of the model: for some frame of the part, the
action faults from the part with the frame, or it has an outcome, with new names apart from `D`,
that does not keep the frame. -/
inductive ThrFault (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (D : Finset 𝔸)
    (c : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) (o : Option Fml) : Prop
  /-- an action of the model faults from the part and a frame -/
  | act {k : S.Kind} {v : S.Arg k}
      {κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X} {g w : W} :
      c = Tree.node ⟨.inl k, v⟩ κ → Join p.1 g w → M.step ⟨k, v⟩ w = none →
      ThrFault M sem D c p o
  /-- an action of the model has, from the part and a frame, an outcome that does not keep the
  frame -/
  | frame {k : S.Kind} {v : S.Arg k}
      {κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X} {g w : W}
      {B : Finset 𝔸} {b : S.Ret k} {w' : W} :
      c = Tree.node ⟨.inl k, v⟩ κ → Join p.1 g w → M.ActStep ⟨k, v⟩ w B b w' → Disjoint B D →
      (∀ h', ¬ Join h' g w') → ThrFault M sem D c p o
  /-- `fork[P, Q]`: `P` is not precise, or the part has no sub-part in it -/
  | fork {P Q : Fml}
      {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, Q)⟩ → Tree (thrSigF 𝔸 Fml S).R X} :
      c = Tree.node ⟨.inr .fork, (P, Q)⟩ κ →
      ¬ (Precise sem P ∧ ∃ pc pp : Part 𝔸 W Fml, pc ∈ sem P ∧ Join pc pp p) →
      ThrFault M sem D c p o
  /-- `stop`: the thread has no run token, or its part is not in the formula of the token -/
  | stop {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X} :
      c = Tree.node ⟨.inr .stop, PUnit.unit⟩ κ → (∀ Q, o = some Q → p ∉ sem Q) →
      ThrFault M sem D c p o
  /-- `join a`: the part has no handle of `a` -/
  | join {a : 𝔸} {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .join, a⟩ → Tree (thrSigF 𝔸 Fml S).R X} :
      c = Tree.node ⟨.inr .join, a⟩ κ →
      ¬ (∃ (Q : Fml) (p₀ : Part 𝔸 W Fml), Join p₀ (hdl W a Q) p) → ThrFault M sem D c p o
  /-- `detach a`: the part has no handle of `a` whose formula has only the empty part -/
  | detach {a : 𝔸}
      {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .detach, a⟩ → Tree (thrSigF 𝔸 Fml S).R X} :
      c = Tree.node ⟨.inr .detach, a⟩ κ →
      ¬ (∃ (Q : Fml) (p₀ : Part 𝔸 W Fml), Join p₀ (hdl W a Q) p ∧ ∀ pq ∈ sem Q, pq = emp) →
      ThrFault M sem D c p o
  /-- `newlock[R]`: `R` is not precise, or the part has no sub-part in it -/
  | newlock {R : Fml}
      {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .newlock, R⟩ → Tree (thrSigF 𝔸 Fml S).R X} :
      c = Tree.node ⟨.inr .newlock, R⟩ κ →
      ¬ (Precise sem R ∧ ∃ pR p₀ : Part 𝔸 W Fml, pR ∈ sem R ∧ Join pR p₀ p) →
      ThrFault M sem D c p o
  /-- `acquire ℓ`: the part has no cell of `ℓ` that is not held -/
  | acquire {ℓ : 𝔸}
      {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .acquire, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X} :
      c = Tree.node ⟨.inr .acquire, ℓ⟩ κ →
      ¬ (∃ (cl : LCell Fml) (p₀ : Part 𝔸 W Fml), cl.held = false ∧ Join p₀ (cell W ℓ cl) p) →
      ThrFault M sem D c p o
  /-- `release ℓ`: the part has no held cell of `ℓ` with a part of the formula beside it -/
  | release {ℓ : 𝔸}
      {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .release, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X} :
      c = Tree.node ⟨.inr .release, ℓ⟩ κ →
      ¬ (∃ (cl : LCell Fml) (p₀ pR p₁ : Part 𝔸 W Fml), cl.held = true ∧
        Join p₀ (cell W ℓ cl) p ∧ pR ∈ sem cl.fml ∧ Join pR p₁ p₀) → ThrFault M sem D c p o
  /-- `destroy ℓ`: the part has not the whole cell of `ℓ`, not held -/
  | destroy {ℓ : 𝔸}
      {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .destroy, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X} :
      c = Tree.node ⟨.inr .destroy, ℓ⟩ κ →
      ¬ (∃ (R : Fml) (p₀ : Part 𝔸 W Fml), Join p₀ (cell W ℓ (LCell.full false R)) p) →
      ThrFault M sem D c p o

/-- A thread of the pool faults, knowing `D`: its tree, its part and its run token are a fault
of a thread. -/
def LFault (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (D : Finset 𝔸)
    (σ : Cfg 𝔸 S W Fml X) : Prop :=
  ∃ t c p, σ.pool.val t = some (c, p) ∧ ThrFault M sem D c p (σ.tok.val t)

end Pool

end SSA
