module

public import Silmaril.SSA.Krishnaswami.Par.ChSim.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/ChInter.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# `∥` up to the choices of the scheduler (lab-assertions-par.md 10.10)

* `Reach.of_inter`: the trees that choices lead to from `c₁ ∥ c₂` are `d₁ ∥ d₂`, `L(d₁, d₂)` and `R(d₁, d₂)`, for
  trees `d₁` and `d₂` that choices lead to from `c₁` and `c₂`.
* `Head.of_inter`, and `head_inter_left` to `head_inter_ret`: the heads of `c₁ ∥ c₂`.  An action of a head of
  one tree, beside a tree that choices lead to from the other; `⊥`, if choices lead one
  of them to `⊥`; a pair of results.
* `Le.inter`: `∥` is monotone.
* `inter_comm_le`, `inter_assoc_le`, `inter_assoc_ge`: `∥` is commutative and associative, up to the
  simulation in both directions.
-/

@[expose] public section

universe u

namespace SSA

open Nom

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X X' Y Y' Z Z' : Type u}

namespace Sched

variable {𝒮 : M.Sched}

/-! ## The trees of an interleaving -/

/-- `T` is `c₁ ∥ c₂`, or one of its two branches, when neither tree has ended. -/
def IForm (𝒮 : M.Sched) (c₁ : Tree S.R X) (c₂ : Tree S.R Y) (T : Tree S.R (X × Y)) : Prop :=
  T = 𝒮.inter c₁ c₂ ∨ ((∀ x, c₁ ≠ Tree.ret x) ∧ (∀ y, c₂ ≠ Tree.ret y) ∧
    (T = 𝒮.interL c₁ c₂ ∨ T = 𝒮.interR c₁ c₂))

end Sched

end Machine

end SSA
