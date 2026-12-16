module

public import Silmaril.SSA.Krishnaswami.Thread.PoolBridgeCut.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolFrameRun.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolUnbridge.lean
   Adapted from revision dc2923236a7349a66e9b3a9670d6590f23c112b5.
   See NOTICES/KrishnaswamiSSA for attribution. -/

/-!
# An environment along frames, as an environment of pools
(notes/concurrent/theorems.md (P9) (b); proofs-pools.md (P9), "(b)")

The bridge (P9) (a) takes a pool beside an environment of pools to a tree of the model beside an
environment along frames (`Env.seg` of `Thread/PoolBridge.lean`).  This file is the way back: an
environment along frames `E` is presented as an environment of pools `E.pool`, beside which the pool
of the one thread `t`, with the empty table and a part with no tokens, is run.

* `BigJoin.eq_emp`, `BigJoin.eq_of_emp`, `BigJoin.join_of_emp`, `BigJoin.of_emp`: a product in which
  no slot, one slot, or two slots have something.
* `Cfg.oneRet T t x p o`: the pool of the one thread `t` after it has returned `x` with the part `p`: no
  thread, and the result in the outbox.  `Cfg.one_dropThr_putOut`: it is the pool after the step
  at `ret x`.  `Cfg.one_setThr'`, `Cfg.one_hole`: the pool of one thread with another tree and part,
  and with a hole.
* `fitsAt_one_fst`, `fitsAt_oneRet_fst`, `one_rest_fst`: with the empty table, the state of the whole
  of such a pool is the state of the thread, or of its result, with the state of the part of the
  environment: nothing else in the pool has state.
* `fitsAt_one`: the pool of one thread with the empty table and a part `(h, ∅)` fits the part
  `(f, ∅)` of the environment if `h · f` is defined.  The whole has the run token of the thread, if
  it has one, and no other token.
* `Env.pool E Fml X`: **the environment along frames `E`, as an environment of pools.**  Its states
  are those of `E`.  The part at a state is the frame, with no tokens.  A move is a move of `E`: it
  is quiet, and the names known after it are those that it makes.  `Env.Named.pool`: it has names if
  `E` has.
* `start_pool`, `fits_pool`: the pool of one thread with the empty table and the part `(h, ∅)`
  starts beside `E.pool`, at a state whose frame fits `h`, and fits its part.
* `Env.log E`: the environment `E` with a log of the names that its moves have made.  A run beside
  `E` that exits is a run beside `E.log`, and the log at the end has the names that the moves of the
  run made (`AExits.log`, `AExits.of_log`).  `Env.Named.log`: it has names if `E` has.

Why no tokens: a part with a token of a lock or of a thread is only run beside a table with the
entry of the lock or of the thread, and the part of the table is not the environment's to take:
see `proofs-pools.md` (P9).
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg Machine

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

/-! ## The pool of one thread, and the pool after it has returned -/

/-- The pool of the one thread `t` after it has returned `x` with the part `p`: no thread, the
result in the outbox, and the run token of `t` if `o` is `some Q`. -/
def Cfg.oneRet (T : Tbl 𝔸 W Fml) (t : 𝔸) (x : X) (p : Part 𝔸 W Fml) (o : Option Fml) :
    Cfg 𝔸 S W Fml X :=
  ⟨T, FMap.empty, tokOne t o, FMap.single t (x, p), emp⟩

end Pool

/-! ## An environment along frames, as an environment of pools -/

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W]

/-- **An environment along frames, as an environment of pools.**  The states are those of `E`.  The
part at a state is the frame, with no tokens.  A move is a move of `E`: it is quiet, and the names
known after it are those that it makes. -/
def Env.pool (E : Env 𝔸 W) (Fml : Type u) [Nominal 𝔸 Fml] (X : Type u) : Pool.Env 𝔸 W Fml X where
  Q := E.Q
  part q := (E.frame q, emp)
  move q B N l acc q' := E.move q B acc q' ∧ N = B ∧ l = .quiet

/-- The action on the states of `E.pool` is that of `E`. -/
instance Env.poolAction (E : Env 𝔸 W) [inst : MulAction (FinPerm 𝔸) E.Q] (Fml : Type u)
    [Nominal 𝔸 Fml] (X : Type u) :
    MulAction (FinPerm 𝔸) (E.pool Fml X).Q := inst

/-! ## An environment with a log of the names made -/

/-- The environment `E` with a log of the names that its moves have made.  A state is a state of
`E` with a set of names; a move is a move of `E`, and puts the names that it makes in the log. -/
def Env.log (E : Env 𝔸 W) : Env 𝔸 W where
  Q := E.Q × Finset 𝔸
  frame s := E.frame s.1
  move s N acc s' := E.move s.1 N acc s'.1 ∧ s'.2 = s.2 ∪ N

/-- The action on the states of `E.log`: that of `E`, and the image of the log. -/
instance Env.logAction (E : Env 𝔸 W) [MulAction (FinPerm 𝔸) E.Q] :
    MulAction (FinPerm 𝔸) E.log.Q where
  smul π s := ((π • s.1 : E.Q), s.2.map π.toEmbedding)
  one_smul s := by
    refine Prod.ext (one_smul (FinPerm 𝔸) (s.1 : E.Q)) (Finset.ext fun a => ?_)
    show a ∈ s.2.map (1 : FinPerm 𝔸).toEmbedding ↔ a ∈ s.2
    rw [FinPerm.mem_map, inv_one, FinPerm.one_apply]
  mul_smul π ρ s := by
    refine Prod.ext (mul_smul π ρ (s.1 : E.Q)) (Finset.ext fun a => ?_)
    show a ∈ s.2.map (π * ρ).toEmbedding ↔ a ∈ (s.2.map ρ.toEmbedding).map π.toEmbedding
    rw [FinPerm.mem_map, FinPerm.mem_map, FinPerm.mem_map, mul_inv_rev, FinPerm.mul_apply]

end SSA
