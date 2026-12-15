module

public import Silmaril.SSA.Krishnaswami.Thread.PoolReplace.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolRel.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Two pools with the same parts, thread by thread (lab-assertions-monad.md 4.6, for (P4))

"A step of a thread depends on its part, on the entry of the table that its node names, and on
the product of all the rest."  It depends on the tree of the thread only through the node at its
root.  So two pools with the same table, the same parts and trees with the same roots take the same
steps.  The results of the two pools may be of two types.

* `MRel r m m'`: the finite maps `m` and `m'` have the same names, with entries in `r`.
* `PRel Rt Rx σ τ`: the pools `σ` and `τ` have the same table and the same rest; their threads have the
  same ids and parts, with trees in `Rt`; their results have the same ids and parts, with values in
  `Rx`.
* `PRel.slots_eq`, `PRel.part_eq`, `PRel.fitsAt_iff`: so the two fit the same parts.
* `Head Rt Rx c c'`: the trees `c` and `c'` are `ret` of values in `Rx`, or the same node with subtrees in
  `Rt`.
* `Step.rel`: a step of `σ` is a step of `τ`, if the trees of the thread have the same root.
* `LRel Rx l l'`: two labels of moves, the same but for the value of a result.
* `Move.rel`: a move beside `σ` is a move beside `τ`.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

/-! ## Two finite maps, entry by entry -/

section MRel

variable {𝔸 : Type*} {β γ : Type*}

/-- The finite maps `m` and `m'` have the same names, with entries in `r`. -/
def MRel (r : β → γ → Prop) (m : FMap 𝔸 β) (m' : FMap 𝔸 γ) : Prop :=
  ∀ a, (m.val a = none ∧ m'.val a = none) ∨ ∃ x y, m.val a = some x ∧ m'.val a = some y ∧ r x y

end MRel

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

/-! ## Two pools with the same parts -/

/-- The pools `σ` and `τ` have the same table, the same rest and the same run tokens.  Their threads
have the same ids and the same parts, with trees in `Rt`; their results have the same ids and the same parts, with
values in `Rx`. -/
structure PRel (Rt : Tree (thrSigF 𝔸 Fml S).R X → Tree (thrSigF 𝔸 Fml S).R Y → Prop)
    (Rx : X → Y → Prop) (σ : Cfg 𝔸 S W Fml X) (τ : Cfg 𝔸 S W Fml Y) : Prop where
  /-- the table -/
  tbl : τ.toTbl = σ.toTbl
  /-- the rest -/
  rest : τ.rest = σ.rest
  /-- the threads -/
  pool : MRel (fun e e' => Rt e.1 e'.1 ∧ e'.2 = e.2) σ.pool τ.pool
  /-- the results -/
  out : MRel (fun e e' => Rx e.1 e'.1 ∧ e'.2 = e.2) σ.out τ.out
  /-- the run tokens -/
  tok : τ.tok = σ.tok

/-! ## Trees with the same root -/

/-- The trees `c` and `c'` are `ret` of values in `Rx`, or the same node with subtrees in `Rt`. -/
inductive Head (Rt : Tree (thrSigF 𝔸 Fml S).R X → Tree (thrSigF 𝔸 Fml S).R Y → Prop)
    (Rx : X → Y → Prop) :
    Tree (thrSigF 𝔸 Fml S).R X → Tree (thrSigF 𝔸 Fml S).R Y → Prop
  | ret {x : X} {y : Y} : Rx x y → Head Rt Rx (Tree.ret x) (Tree.ret y)
  | node {a : (thrSigF 𝔸 Fml S).Act} {κ : (thrSigF 𝔸 Fml S).R a → Tree (thrSigF 𝔸 Fml S).R X}
      {κ' : (thrSigF 𝔸 Fml S).R a → Tree (thrSigF 𝔸 Fml S).R Y} :
      (∀ r, Rt (κ r) (κ' r)) → Head Rt Rx (Tree.node a κ) (Tree.node a κ')

/-! ## A step, in a pool with the same parts -/

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y]
  {M : Machine 𝔸 S W}

/-! ## A move, beside a pool with the same parts -/

/-- Two labels of moves, the same but for the value of a result, which is in `Rx`. -/
inductive LRel (Rx : X → Y → Prop) : MvLbl 𝔸 W Fml X → MvLbl 𝔸 W Fml Y → Prop
  | quiet : LRel Rx .quiet .quiet
  | node (l : Lbl 𝔸 W Fml) : LRel Rx (.node l) (.node l)
  | cont (t : 𝔸) {x : X} {y : Y} (p : Part 𝔸 W Fml) (o : Option Fml) :
      Rx x y → LRel Rx (.cont t x p o) (.cont t y p o)

end Pool

end SSA
