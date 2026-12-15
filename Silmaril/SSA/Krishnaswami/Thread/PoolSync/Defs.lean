module

public import Silmaril.SSA.Krishnaswami.Thread.PoolUntil.Thms
public import Silmaril.SSA.Krishnaswami.Par.Safe.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolSync.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Two pools that go on with two continuations (lab-assertions-monad.md 4.6, for (P4))

The pool `σ` is a pool `σ₀` whose threads go on with `d` when they return, and `σ'` is `σ₀` whose threads go
on with `d'`.  Until a thread returns the two take the same steps.  Only the thread `t` returns:
the others are safe for no result.  When `t` returns `z`, the two pools differ at one thread, which
is at `d z` in one and at `d' z` in the other: if `d z ≤ d' z`, (P3) gives that `σ` is below `σ'`.

* `Step.ids`, `Move.ids`: the ids of a pool after a step, and after a move.  `Step.tok_of`,
  `Move.tok_of`: a step keeps the run token of a thread that it does not make, and a move keeps the
  run token of a thread.
* `GoodQ.mono`, `GoodQ.good`: a good pool, knowing more, and for any result.
* `Bnd d a u`: the tree `u` is `a`, which returns on the left, or goes on with `d` on the right.
* `syncPost t Qt`: the postconditions at `ret`: the thread `t` returns on the right in `Qt`, and no other
  thread does.
* `Sync M sem d d' t Qt D σ₀ σ σ' g`: `σ` is `σ₀` followed by `d`, `σ'` is `σ₀` followed by `d'`, and `σ₀` and `σ` are good.
* `SyncSt`: two such pools beside an environment with names, with the names of the state known.
* `Sync.step`, `Sync.move`: a step and a move of `σ` are a step and a move of `σ'`, if `t` has not returned.
* `Sync.poolLe`: **`σ` is below `σ'`**, if `d z ≤ d' z` at the parts of `Qt`.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}

/-! ## A tree that goes on with a continuation -/

variable {Y Z : Type u}

/-- The tree `u` is the tree `a`, which returns its results on the left and goes on with `d` at its
results on the right. -/
def Bnd (d : Z → Tree (thrSigF 𝔸 Fml S).R Y) (a : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ Z))
    (u : Tree (thrSigF 𝔸 Fml S).R Y) : Prop :=
  u = Tree.bind a (Sum.elim Tree.ret d)

/-- The value `z` is `y`, on the left. -/
def InlRel (z : Y ⊕ Z) (y : Y) : Prop := z = Sum.inl y

/-- The postconditions at `ret` of the threads of a pool whose thread `t` goes on with a
continuation: `t` returns on the right in `Qt`, and no other thread returns on the right. -/
def syncPost (t : 𝔸) (Qt : Finset 𝔸 → Set (Z × Part 𝔸 W Fml)) (s : 𝔸) (D : Finset 𝔸) :
    Set ((Y ⊕ Z) × Part 𝔸 W Fml) :=
  {e | ∀ z, e.1 = Sum.inr z → s = t ∧ (z, e.2) ∈ Qt D}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

/-! ## Two pools that go on with two continuations -/

/-- The pool `σ` is `σ₀`, whose threads go on with `d`, and `σ'` is `σ₀`, whose threads go on with `d'`.  The pool
`σ₀` is good: its thread `t` returns on the right in `Qt`, and no other thread returns on the right.
The pool `σ` is good. -/
structure Sync (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (d d' : Z → Tree (thrSigF 𝔸 Fml S).R Y) (t : 𝔸) (Qt : Finset 𝔸 → Set (Z × Part 𝔸 W Fml))
    (D : Finset 𝔸) (σ₀ : Cfg 𝔸 S W Fml (Y ⊕ Z)) (σ σ' : Cfg 𝔸 S W Fml Y) (g : Part 𝔸 W Fml) :
    Prop where
  /-- the pool before the continuations is good -/
  shadow : GoodQ M sem (syncPost t Qt) D σ₀ g
  /-- the first pool goes on with `d` -/
  left : PRel (Bnd d) InlRel σ₀ σ
  /-- the second pool goes on with `d'` -/
  right : PRel (Bnd d') InlRel σ₀ σ'
  /-- the first pool is good -/
  good : Good M sem D σ g

/-! ## The two pools beside an environment -/

variable {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]

/-- Two states of the two pools beside `E`: they know the same names, with the same state of `E`, and
the names of the first are known.  The id `t` is known, and while `t` is a thread it may stop with
a part of `Sp`, by its run token.  The flag says whether the thread `t` has returned on the right. -/
inductive SyncSt (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (d d' : Z → Tree (thrSigF 𝔸 Fml S).R Y) (t : 𝔸)
    (Qt : Finset 𝔸 → Set (Z × Part 𝔸 W Fml)) (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)) (b : Prop) :
    Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q → Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q → Prop
  | mk {D : Finset 𝔸} {σ₀ : Cfg 𝔸 S W Fml (Y ⊕ Z)} {σ σ' : Cfg 𝔸 S W Fml Y} {q : E.Q} :
      Sync M sem d d' t Qt D σ₀ σ σ' (E.part q) → Known E D σ q → t ∈ D →
      (t ∈ σ.pool.dom → StopOk sem Sp (σ.tok.val t)) →
      (b ↔ ∃ z p, σ₀.pool.val t = some (Tree.ret (Sum.inr z), p)) →
      SyncSt M sem E d d' t Qt Sp b (D, σ, q) (D, σ', q)

end Pool

end SSA
