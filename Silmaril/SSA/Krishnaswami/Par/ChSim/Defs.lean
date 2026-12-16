module

public import Silmaril.SSA.Krishnaswami.Par.Interleave.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/ChSim.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Simulation up to the choices of the scheduler (lab-assertions-par.md 10.10)

`(c₁ ∥ c₂) ∥ c₃` and `c₁ ∥ (c₂ ∥ c₃)` are different trees: their choices are nested differently.  This
file defines the relation in which they are compared.

* `Sched.Reach t t'`: choices of the scheduler lead from `t` to `t'`.
* `Sched.Head t h`: moreover the scheduler does not choose at `h`.  So `h` is `⊥`, a leaf, or
  a node of an action of a thread.
* `Sched.Le ρ t t'`: `t'` simulates `t`.  `t` has ended exactly if `t'` has, and then the results are
  related by `ρ`.  Every head of `t` is matched by a head of `t'`: both `⊥`, or leaves with
  results related by `ρ`, or nodes of the same action whose subtrees are related again.  It is
  the greatest such relation.

`Le` is reflexive and transitive, and `;` is monotone (`Le.refl`, `Le.trans`, `Le.bind`).  A
choice of `t` is matched by choices of `t'` (`Le.reach_left`).

It is a simulation and not a bisimulation, and it is used in both directions.  The two
trees above are not bisimilar: the first can choose `c₁` over `c₂`, and then run `c₃`.

That a tree has ended is matched exactly, and not up to choices: `race` and `;;` stop at the
step at which a tree ends, and so they tell `ret x` from a choice that leads to `ret x`.
-/

@[expose] public section

universe u

namespace SSA

open Nom

/-- Two trees that are matched: both `⊥`, or leaves with related results, or nodes of the
same action with related subtrees. -/
inductive Tree.Match {Act : Type u} {R : Act → Type u} {X X' : Type u} (ρ : X → X' → Prop)
    (r : Tree R X → Tree R X' → Prop) : Tree R X → Tree R X' → Prop
  | ret {x : X} {x' : X'} : ρ x x' → Tree.Match ρ r (Tree.ret x) (Tree.ret x')
  | bot : Tree.Match ρ r ⊥ ⊥
  | node (a : Act) {κ : R a → Tree R X} {κ' : R a → Tree R X'} :
      (∀ b, r (κ b) (κ' b)) → Tree.Match ρ r (Tree.node a κ) (Tree.node a κ')

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X X' X'' Y Y' : Type u}

namespace Sched

variable (𝒮 : M.Sched)

/-- One choice of the scheduler: from `ch ▹ κ` to `κ l` or to `κ r`. -/
def ChStep (t t' : Tree S.R X) : Prop :=
  ∃ κ : S.R 𝒮.ch → Tree S.R X, t = Tree.node 𝒮.ch κ ∧ (t' = κ 𝒮.l ∨ t' = κ 𝒮.r)

/-- Choices of the scheduler, any number of them. -/
def Reach (t t' : Tree S.R X) : Prop := Relation.ReflTransGen 𝒮.ChStep t t'

/-- The scheduler does not choose at `t`. -/
def NoCh (t : Tree S.R X) : Prop := ∀ κ : S.R 𝒮.ch → Tree S.R X, t ≠ Tree.node 𝒮.ch κ

/-- A head of `t`: choices of the scheduler lead to it, and the scheduler does not choose
at it. -/
def Head (t h : Tree S.R X) : Prop := 𝒮.Reach t h ∧ 𝒮.NoCh h

variable {𝒮}

/-! ## The simulation -/

variable (𝒮)

/-- One unfolding of the simulation. -/
def LeF (ρ : X → X' → Prop) (r : Tree S.R X → Tree S.R X' → Prop) (t : Tree S.R X)
    (t' : Tree S.R X') : Prop :=
  (∀ x, t = Tree.ret x → ∃ x', t' = Tree.ret x' ∧ ρ x x') ∧
    (∀ x', t' = Tree.ret x' → ∃ x, t = Tree.ret x) ∧
    ∀ h, 𝒮.Head t h → ∃ h', 𝒮.Head t' h' ∧ Tree.Match ρ r h h'

/-- `t'` simulates `t`, up to the choices of the scheduler, with results related by `ρ`. -/
def Le (ρ : X → X' → Prop) (t : Tree S.R X) (t' : Tree S.R X') : Prop :=
  ∃ r : Tree S.R X → Tree S.R X' → Prop, r t t' ∧ ∀ t t', r t t' → 𝒮.LeF ρ r t t'

end Sched

end Machine

end SSA
