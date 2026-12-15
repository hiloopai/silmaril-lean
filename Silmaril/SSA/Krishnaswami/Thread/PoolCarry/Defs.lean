module

public import Silmaril.SSA.Krishnaswami.Thread.PoolFrame.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolEnv.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolCarry.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# A step of a pool, in another pool (lab-assertions-monad.md 4.6, Lemmas 1 and 2)

"A step of a thread depends on its part, on the entry of the table that its node names, and on
the product of all the rest."  So a step of a thread of a pool is a step of the same thread in
another pool that has the same table, the same thread, and the same product of the rest.

* `fmap_insert_comm`, `fmap_erase_insert_comm`, `fmap_erase_insert_self`, `fmap_insert_eq_self`,
  `fmap_single_insert`: finite maps.
* `bigJoin_shift`: a part `f` of one slot of a product goes to another slot.
* `Step.mem_pool`: the thread that takes a step is in the pool.
* `Carries R ok`: the relation `R` between pools is kept when the table changes in both, and when a
  thread or a result that is `ok` is put in both or leaves both.
* `Step.carry`: a step of the pool `σ` is a step of a pool `τ` in `R` with it.
* `Move.carry`: so for a move of the environment.
* `MvOk sem g l g'`: the label `l` can be a move from the part `g` to the part `g'`, beside some pool.
* `TAct.restrict`: a node done with a part `g · f`, which can be done with `g` on some table, is done
  with `g`.  `EAct.frame`, `EAct.restrict`: so for a node of the environment, to a part `g' · f`.
  `Move.frame`, `Move.restrict`: a move with the part `g` is the move with `g · f`.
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

/-! ## Moves, with a frame -/

/-- The label `l` can be a move from the part `g` to the part `g'`, beside some pool. -/
def MvOk (sem : Fml → Set (Part 𝔸 W Fml)) (g : Part 𝔸 W Fml) :
    MvLbl 𝔸 W Fml X → Part 𝔸 W Fml → Prop
  | .quiet, g' => g'.2 = g.2
  | .node l, g' => ∃ T T' : Tbl 𝔸 W Fml, EAct sem T g l T' g'
  | .cont t _ p o, g' => ∃ p', Join p (optTok W t o) p' ∧ Join g p' g'

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

/-! ## A relation that steps keep -/

/-- The relation `R` between pools is kept when the table changes in both, and when a thread, a
run token or a result that is `ok` is put in both, or leaves both. -/
structure Carries (R : Cfg 𝔸 S W Fml X → Cfg 𝔸 S W Fml X → Prop) (ok : 𝔸 → Prop) : Prop where
  /-- the table -/
  tbl : ∀ {σ τ : Cfg 𝔸 S W Fml X} (T : Tbl 𝔸 W Fml), R σ τ → R (σ.withTbl T) (τ.withTbl T)
  /-- a thread is put -/
  setThr : ∀ {σ τ : Cfg 𝔸 S W Fml X} {s : 𝔸} (c : Tree (thrSigF 𝔸 Fml S).R X)
    (p : Part 𝔸 W Fml), R σ τ → ok s → R (σ.setThr s c p) (τ.setThr s c p)
  /-- a thread leaves -/
  dropThr : ∀ {σ τ : Cfg 𝔸 S W Fml X} {s : 𝔸}, R σ τ → ok s → R (σ.dropThr s) (τ.dropThr s)
  /-- a result is put -/
  putOut : ∀ {σ τ : Cfg 𝔸 S W Fml X} {s : 𝔸} (x : X) (p : Part 𝔸 W Fml), R σ τ → ok s →
    R (σ.putOut s x p) (τ.putOut s x p)
  /-- a result leaves -/
  dropOut : ∀ {σ τ : Cfg 𝔸 S W Fml X} {s : 𝔸}, R σ τ → ok s → R (σ.dropOut s) (τ.dropOut s)
  /-- a run token is put -/
  setTok : ∀ {σ τ : Cfg 𝔸 S W Fml X} {s : 𝔸} (Q : Fml), R σ τ → ok s →
    R (σ.setTok s Q) (τ.setTok s Q)
  /-- a run token leaves -/
  dropTok : ∀ {σ τ : Cfg 𝔸 S W Fml X} {s : 𝔸}, R σ τ → ok s → R (σ.dropTok s) (τ.dropTok s)

end Pool

end SSA
