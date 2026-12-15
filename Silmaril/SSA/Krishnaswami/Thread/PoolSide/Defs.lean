module

public import Silmaril.SSA.Krishnaswami.Thread.PoolFrameRun.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolSide.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Two pools side by side: the parts (lab-assertions-monad.md 4.6, Lemma 2)

"In the run of `π₁ ∪ π₂` along `e` the rest is the parts of the other threads of `π₁` and of `π₂`, the table, the
outbox, the rest, and the part of `e`; in the run of `π₁` along `e₁` the parts of `π₂` are in the part of the
environment."

* `Mix m m₁ m₂`: the finite map `m` is `m₁` and `m₂`, which have no name in common.
* `Tbl.nil`: the table with no entry.
* `Split σ σ₁ σ₂`: the pool `σ` is `σ₁` and `σ₂` side by side.  The table is with `σ₁`; `σ₂` has the table with
  no entry.  The threads, the run tokens and the results are those of the two, and the rest is the
  product of the two.  A thread and its run token are in the same one of the two.
* `Cfg.core`: the slots of a pool other than its rest and the environment.  `Cfg.prod_iff`: the
  product of a pool, as the product of the core, the rest and the environment.
* `Split.prod_iff`: **the product is the same in the two readings.**  The product of `σ` beside `g` is the
  product of `σ₁` beside the product of `σ₂` beside `g`.  `Split.side_exists`: that product is defined.
* `Split.fitsAt_left`, `Split.fitsAt_of_left`: so the fit is the same condition.
* `Split.carries`: a change in `σ₁` is a change in `σ`.  `Split.setThr_right` and the others: a change in `σ₂`.
* `Split.start`: a pool is one of its threads and the rest of it side by side.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

/-! ## Two maps side by side -/

section Mix

variable {𝔸 : Type*} {β : Type*}

/-- The finite map `m` is `m₁` and `m₂`, which have no name in common. -/
def Mix (m m₁ m₂ : FMap 𝔸 β) : Prop :=
  ∀ a, (m.val a = m₁.val a ∧ m₂.val a = none) ∨ (m.val a = m₂.val a ∧ m₁.val a = none)

end Mix

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

/-- The table with no entry. -/
def Tbl.nil : Tbl 𝔸 W Fml := ⟨FMap.empty, FMap.empty⟩

/-! ## The core of a pool -/

namespace Cfg

/-- The slots of a pool other than its rest and the environment. -/
def core (σ : Cfg 𝔸 S W Fml X) : Finset (Slot 𝔸) := (σ.slots.erase .env).erase .rest

end Cfg

/-! ## Two pools side by side -/

/-- The pool `σ` is `σ₁` and `σ₂` side by side.  The table is with `σ₁`. -/
structure Split (σ σ₁ σ₂ : Cfg 𝔸 S W Fml X) : Prop where
  /-- the table is with the first -/
  tbl : σ₁.toTbl = σ.toTbl
  /-- the second has the table with no entry -/
  nil : σ₂.toTbl = Tbl.nil
  /-- the threads -/
  pool : Mix σ.pool σ₁.pool σ₂.pool
  /-- the run tokens -/
  tok : Mix σ.tok σ₁.tok σ₂.tok
  /-- the first has no run token of a thread, or of a result, of the second -/
  tokL : ∀ s, s ∈ σ₂.pool.dom ∪ σ₂.out.dom → σ₁.tok.val s = none
  /-- the second has no run token of a thread, or of a result, of the first -/
  tokR : ∀ s, s ∈ σ₁.pool.dom ∪ σ₁.out.dom → σ₂.tok.val s = none
  /-- the results -/
  out : Mix σ.out σ₁.out σ₂.out
  /-- the rest -/
  rest : Join σ₁.rest σ₂.rest σ.rest

end Pool

end SSA
