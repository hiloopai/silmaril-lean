module

public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolUnbridge.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolUnbridgeRun.lean
   Adapted from revision dc2923236a7349a66e9b3a9670d6590f23c112b5.
   See NOTICES/KrishnaswamiSSA for attribution. -/

/-!
# The pool of a tree of the model beside `E.pool`, and the tree beside `E`
(notes/concurrent/theorems.md (P9) (b); proofs-pools.md (P9), "(b)")

`c` is a tree of the model, `h` a state and `E` an environment along frames.  The pool of the one
thread `t` with the tree `Tree.thrF c`, the empty table and the part `(h, ∅)`, beside the environment of
pools `E.pool`, shows what `c` shows from `h` beside `E`.

From the tree to the pool, by the bridge:

* `along_poolSeg`: a run of `c` beside `E` is a run of the first segment of `Tree.thrF c`, which is
  `c ; ret ∘ inl`, beside `E.pool.seg`.  The state of `E.pool.seg` is the pool with a hole, which no
  move changes, the state of `E`, and the frame.
* `ends_of_along`, `covers_of_along`, `divAt_of_along`, `infs_of_along`: what `c` shows beside `E`, the
  pool shows beside `E.pool`.  At an exit of `c` with `x` and `h'` the pool takes the step of `ret x`, and
  ends at `Cfg.oneRet Tbl.nil t x (h', ∅) o`.

From the pool to the tree, directly:

* `Back E t o u v`: a state of the pool beside `E.pool` and a state of the tree beside `E`.  The pool
  is the pool of `t` with the tree and the state of the tree, or the tree is `ret x` and the pool is
  that of `t` returned.  The pool knows more names.
* `Back.step`, `Back.move`, `Back.bot`: a step of the pool is a step of the tree, or the step of
  `ret x`, after which the pool has no step; a move is a move; a pool at `⊥` is the tree `⊥`.
  `Back.reach`, `Back.div`, `Back.inf`.
* `along_of_ends`, `along_of_covers`, `along_of_divAt`, `along_of_infs`: what the pool shows beside
  `E.pool`, `c` shows beside `E`.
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
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

/-! ## From the pool to the tree -/

/-- A state of the pool of the one thread `t` beside `E.pool`, and a state of a tree of the model
beside `E`.  The pool is the pool of `t` with the tree and the state, or the tree is `ret x` and the
pool is that of `t` returned with `x` and the state.  The pool knows the names that the tree knows,
and the names of the pool are known. -/
inductive Back (E : SSA.Env 𝔸 W) [MulAction (FinPerm 𝔸) E.Q] (t : 𝔸) (o : Option Fml) :
    Finset 𝔸 × Cfg 𝔸 S W Fml X × (E.pool Fml X).Q → Finset 𝔸 × Tree S.R X × W × E.Q → Prop
  /-- the thread runs -/
  | run {Dp Da : Finset 𝔸} {c : Tree S.R X} {h : W} {q : E.Q} : Da ⊆ Dp →
      Known (E.pool Fml X) Dp
        (Cfg.one Tbl.nil t (Tree.thrF c) ((h, emp) : Part 𝔸 W Fml) o : Cfg 𝔸 S W Fml X) q →
      Back E t o (Dp, Cfg.one Tbl.nil t (Tree.thrF c) ((h, emp) : Part 𝔸 W Fml) o, q) (Da, c, h, q)
  /-- the thread has returned -/
  | ret {Dp Da : Finset 𝔸} {x : X} {h : W} {q : E.Q} : Da ⊆ Dp →
      Known (E.pool Fml X) Dp
        (Cfg.oneRet Tbl.nil t x ((h, emp) : Part 𝔸 W Fml) o : Cfg 𝔸 S W Fml X) q →
      Back E t o (Dp, Cfg.oneRet Tbl.nil t x ((h, emp) : Part 𝔸 W Fml) o, q)
        (Da, Tree.ret x, h, q)

end Pool

end SSA
