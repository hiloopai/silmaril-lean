module

public import Silmaril.SSA.Krishnaswami.Thread.Safe.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/SafeLaws.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The rules of safety for a thread with ids (lab-assertions-threads.md §3, §9)

The rules of `Par/Safe.lean` and of the frame of `Par/SafeSpawn.lean`, for `SafeT` and for
`SafeTot`.
The rules hold in each mode `tot`.

* `Tree.node_mk_inj`, `Tree.node_kind_eq`: equal nodes have the same kind, argument and subtrees.
* `safeTF_base`, `safeTF_stop`, `safeTF_fork`, `safeTF_join`, `safeTF_detach`, `safeTF_newlock`,
  `safeTF_acquire`, `safeTF_release`, `safeTF_destroy`: one unfolding of a node, for any relation,
  if the names known support the node and its clause of `SafeTF` holds.
* `SafeTF.node_map`: one unfolding of a node, from one unfolding of a node with the same action and
  other subtrees.
* `framePostT`, `frameStop`: the postconditions beside a frame.  `SafeTF.frame`: one unfolding
  beside a frame.

For the greatest relation `SafeT`:

* `safeT_base`, `safeT_stop`, `safeT_fork`, `safeT_join`, `safeT_detach`, `safeT_newlock`,
  `safeT_acquire`, `safeT_release`, `safeT_destroy`: a node is safe if its clause holds.
* `SafeT.conseq`: weaker postconditions.
* `SafeT.bind`: sequencing.  The second tree runs at the level of the first, with the lockset at
  which the first ended.  The postcondition at `stop` is the same for the two trees.
* `SafeT.frame`: the frame rule.  The frame is any part.  At `fork` the frame goes to the parent.
* `SafeT.dagger`: the rule for loops.  The invariant depends on the lockset.  In the total mode the
  loop is asked not to be `⊥` from a state of the invariant.

For the least relation `SafeTot`:

* `safeTot_base`, `safeTot_stop`, `safeTot_fork`, `safeTot_join`, `safeTot_detach`,
  `safeTot_newlock`, `safeTot_acquire`, `safeTot_release`, `safeTot_destroy`.
* `SafeTot.conseq`, `SafeTot.bind`, `SafeTot.frame`: the same laws, by induction.
* `SafeTot.dagger`: the rule for loops with a variant.  Each round goes down in a well-founded
  order, or leaves the loop.

A child of a `fork` is safe for an empty postcondition at `ret`.  So in the rules for `bind` and for
`dagger` nothing is asked of the second tree for it.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Tree

/-- Two nodes with actions of the same kind are equal only if the arguments and the subtrees
are. -/
theorem node_mk_inj {S : ActSig.{u}} {X : Type u} {k : S.Kind} {v v' : S.Arg k}
    {κ κ' : S.Ret k → Tree S.R X}
    (e : Tree.node (R := S.R) ⟨k, v⟩ κ = Tree.node (R := S.R) ⟨k, v'⟩ κ') : v = v' ∧ κ = κ' := by
  obtain rfl : v = v' := eq_of_heq (ActSig.Act.mk.inj (Tree.node_act_inj e)).2
  exact ⟨rfl, Tree.node_inj e⟩

/-- Two equal nodes have actions of the same kind. -/
theorem node_kind_eq {S : ActSig.{u}} {X : Type u} {a a' : S.Act} {κ : S.R a → Tree S.R X}
    {κ' : S.R a' → Tree S.R X} (e : Tree.node a κ = Tree.node a' κ') : a.kind = a'.kind :=
  congrArg ActSig.Act.kind (Tree.node_act_inj e)

end Tree

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {tot : Prop} {Fml : Type u} [Nominal 𝔸 Fml]
  {sem : Fml → Set (Part 𝔸 W Fml)} {lvl : Fml → ℕ}
  {X : Type u} [Nominal 𝔸 X] {Y : Type u} [Nominal 𝔸 Y]

/-! ## The frame rule -/

/-- A postcondition at `ret` beside a frame. -/
def framePostT (Q : PostT 𝔸 W Fml X) (f : Part 𝔸 W Fml) : PostT 𝔸 W Fml X :=
  fun O D => {y | ∃ p, Join p f y.2 ∧ (y.1, p) ∈ Q O D}

/-- A postcondition at `stop` beside a frame. -/
def frameStop (Sp : PostP 𝔸 W Fml) (f : Part 𝔸 W Fml) : PostP 𝔸 W Fml :=
  fun O D => {y | ∃ p, Join p f y ∧ p ∈ Sp O D}

end Machine

end SSA
