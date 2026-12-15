module

public import Silmaril.SSA.Krishnaswami.Par.Triple.Thms
public import Silmaril.SSA.Krishnaswami.Tree.Elim.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/Interleave.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The interleaving of two trees (lab-assertions-par.md §10)

`par` is not a node of a tree.  It is an operation on trees, for a machine with one more
action, the choice of a scheduler.

* `Tree.elim` (`Tree/Elim.lean`): case analysis on a tree: `⊥`, a leaf, or a node.
* `Sched`: an action `ch` with two results, `l` and `r`, that does not change the state.
* `Sched.inter c₁ c₂`: the tree that chooses a side, takes the next action of that side, and
  goes on.  A side that has ended is not chosen: the other side runs to its end
  (`inter_ret_left`, `inter_ret_right`).  It is a loop (`Tree.dagger`) whose state is the
  pair of trees.  `inter_eq` is its unfolding, with `interL` and `interR` the two branches.
* `smul_inter`: it is equivariant, so it has the supports of its two trees.
* `exitsD_inter_iff`, `exitsTo_inter_iff`: the runs of `inter c₁ c₂` that exit are the runs of
  the pool of `c₁` and `c₂` that exit.
* `divD_inter_iff`: the same for divergence.
* `not_faults_inter`: it does not fault if no thread of the pool does.
* The rule of `par` as a triple of the tree `inter c₁ c₂` is in `Par/Safe.lean`.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Tree

variable {Act : Type u} {R : Act → Type u} {X Y : Type u} {α : Type*}

/-- One side of an interleaving.  The first tree has ended: run the second.  It is at an
action: take it, and go on with `k`.  It is `⊥`: `⊥`. -/
noncomputable def side {Z : Type u} (f : X → Y → Z) (k : Tree R X → Tree R Y → Tree R Z)
    (c₁ : Tree R X) (c₂ : Tree R Y) : Tree R Z :=
  c₁.elim (fun x => c₂.bind fun y => ret (f x y)) (fun a κ => node a fun b => k (κ b) c₂) ⊥

section Side

variable {Z : Type u} (f : X → Y → Z) (k : Tree R X → Tree R Y → Tree R Z)

theorem side_ret (x : X) (c₂ : Tree R Y) : side f k (ret x) c₂ = c₂.bind fun y => ret (f x y) :=
  elim_ret _ _ _ _

theorem side_node (a : Act) (κ : R a → Tree R X) (c₂ : Tree R Y) :
    side f k (node a κ) c₂ = node a fun b => k (κ b) c₂ :=
  elim_node _ _ _ _ _

theorem side_bot (c₂ : Tree R Y) : side f k (⊥ : Tree R X) c₂ = ⊥ :=
  elim_bot _ _ _

end Side

end Tree

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  (M : Machine 𝔸 S W) {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

/-- The choice of a scheduler: an action with two results and no names, whose step gives
either result and does not change the state. -/
structure Sched where
  ch : S.Act
  l : S.R ch
  r : S.R ch
  ne : l ≠ r
  fix_ch : ∀ π : FinPerm 𝔸, π • ch = ch
  fix_res : ∀ (π : FinPerm 𝔸) (b : S.Ret ch.kind), π • b = b
  step_eq : ∀ w, M.step ch w = some {o | o = Res.mk ∅ (l, w) ∨ o = Res.mk ∅ (r, w)}

variable {M}

namespace Sched

variable (𝒮 : M.Sched)

open Classical in
/-- Choose a side and take its next action. -/
noncomputable def choose (p : Tree S.R X × Tree S.R Y) :
    Tree S.R ((X × Y) ⊕ (Tree S.R X × Tree S.R Y)) :=
  Tree.node 𝒮.ch fun b =>
    if b = 𝒮.l then
      Tree.side (fun x y => Sum.inl (x, y)) (fun t u => Tree.ret (Sum.inr (t, u))) p.1 p.2
    else
      Tree.side (fun y x => Sum.inl (x, y)) (fun u t => Tree.ret (Sum.inr (t, u))) p.2 p.1

/-- The body of the loop.  If a side has ended, the other runs to its end.  If not, the
scheduler chooses. -/
noncomputable def body (p : Tree S.R X × Tree S.R Y) :
    Tree S.R ((X × Y) ⊕ (Tree S.R X × Tree S.R Y)) :=
  p.1.elimRet (fun x => p.2.bind fun y => Tree.ret (Sum.inl (x, y)))
    (p.2.elimRet (fun y => p.1.bind fun x => Tree.ret (Sum.inl (x, y))) (𝒮.choose p))

/-- The interleaving of two trees. -/
noncomputable def inter (c₁ : Tree S.R X) (c₂ : Tree S.R Y) : Tree S.R (X × Y) :=
  Tree.dagger 𝒮.body (c₁, c₂)

/-- The scheduler chose the first tree. -/
noncomputable def interL (c₁ : Tree S.R X) (c₂ : Tree S.R Y) : Tree S.R (X × Y) :=
  Tree.side (fun x y => (x, y)) (fun t u => 𝒮.inter t u) c₁ c₂

/-- The scheduler chose the second tree. -/
noncomputable def interR (c₁ : Tree S.R X) (c₂ : Tree S.R Y) : Tree S.R (X × Y) :=
  Tree.side (fun y x => (x, y)) (fun u t => 𝒮.inter t u) c₂ c₁

end Sched

/-- The names of a pool are known: `D` supports both trees and has the names of the state. -/
structure Known (D : Finset 𝔸) (c₁ : Tree S.R X) (c₂ : Tree S.R Y) (w : W) : Prop where
  s₁ : Supports (↑D : Set 𝔸) c₁
  s₂ : Supports (↑D : Set 𝔸) c₂
  sw : supp w ⊆ D

/-! ## The rule of `par` -/

variable (𝔸) in
/-- The postcondition of `par`: the state is two parts, one for each result. -/
def parPost (Q₁ : Set (X × W)) (Q₂ : Set (Y × W)) : Set ((X × Y) × W) :=
  {p | ∃ h₁ h₂, Join h₁ h₂ p.2 ∧ (p.1.1, h₁) ∈ Q₁ ∧ (p.1.2, h₂) ∈ Q₂}

end Machine

end SSA
