module

public import Silmaril.SSA.KrishnaswamiValidity.Thread.PoolValid.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolLoopCong6.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolValidSafe.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

/-!
# Safety gives validity on runs (invariant-safety.md 1.1, (H2))

A tree that is safe with its part (`SafeDRev`) is valid on runs with it (`ValidRuns`), for the same
postconditions, if they grow with the names known.  The pool of a safe tree is good, a good pool
stays good along a run, and a good pool has no fault of a thread (`GoodQRev.not_lfault`).  The results
in the outbox are in the postcondition (`KeptRev`, `PoolLoopCong3.lean`).  A good pool has its threads
safe for the formula of their run token at `stop`; that the thread `t` is at `stop` only with a part of
`Sp` is kept beside it (`KeptS.thr`).

* `Step.gone_of_stop`: after the step of a thread at `stop`, the thread is not in the pool.
* `KeptS M sem t Q Sp D σ g`: the pool is good for a thread `t` that only returns, in `Q`; its results
  are in `Q`; and the thread `t`, while it is in the pool, is safe for `Q` at `ret` and `Sp` at `stop`.
* `KeptS.sys_step`, `KeptS.sys_move`, `KeptS.reach`: a run keeps it.  `keptS_one`: the pool of one safe
  thread has it.  `KeptS.okAt`: a state with it is as (R) asks.
* `Machine.SafeDRev.validRuns`: **(S) gives (R).**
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
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}

/-- The pool `σ` is good for a thread `t` that only returns, in `Q`; its outbox has only results of
`t`, in `Q`; the names known have `t`; and the thread `t`, while it is in the pool, is safe with its
part for `Q` at `ret` and `Sp` at `stop`. -/
structure KeptS (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (t : 𝔸)
    (Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)) (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml))
    (D : Finset 𝔸) (σ : Cfg 𝔸 S W Fml X) (g : Part 𝔸 W Fml) : Prop where
  /-- the pool is good, and its results are in `Q` -/
  kept : KeptRev M sem t Q D σ g
  /-- the id of the thread is known -/
  id : t ∈ D
  /-- the thread `t` is safe, for `Sp` at `stop` -/
  thr : ∀ c r, σ.pool.val t = some (c, r) → M.SafeDRev sem Q Sp D c r

end Pool

end SSA
