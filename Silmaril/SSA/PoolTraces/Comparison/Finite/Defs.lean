module

public import Silmaril.SSA.Krishnaswami.Thread.PoolLoopCong.Thms

/-! State maps, loop hypotheses and finite cutoffs.

Adapted from **Neel Krishnaswami**, *ssa-v2*,
`lean/SSA/Thread/PoolUnif.lean` at
`80af2fe13a635dcfe2aaed09ec869b06abf3b19f`. See `docs/projects/ssa-pool-comparison.md`. -/

@[expose] public section

universe u

namespace SSA

namespace Tree

variable {Act : Type u} {R : Act → Type u} {X Y Z V : Type u}

/-- The results of a round, with `τ` at a state that goes round. -/
noncomputable def rmap (τ : X → Z) : Y ⊕ X → Tree R (Y ⊕ Z) :=
  Sum.elim (fun y => ret (Sum.inl y)) fun x => ret (Sum.inr (τ x))

end Tree

open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A A' Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}

/-- **The hypotheses of uniformity**, but the premise.  `J` is an invariant of the loop `c` at `A`, and
`J'` of the loop `c'` at `A'`: each body is safe from each part of its invariant, for the invariant again
where it does not exit.  `τ` takes the parts of `J` to parts of `J'`.  The machine has (W1), its actions
are persistent, it is equivariant and invents no name. -/
structure UnifHyp (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)) (J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml))
    (sd : Finset 𝔸) (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A))
    (c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')) (τ : A → A') : Prop where
  hW : NomSepAlg.W1 𝔸 W
  hM : ∀ a, M.PersAct a
  hE : M.Equivariant
  hI : M.NoInvent
  hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ)
  hJ : ∀ D₁ D₂, D₁ ⊆ D₂ → J D₁ ⊆ J D₂
  hJ' : ∀ D₁ D₂, D₁ ⊆ D₂ → J' D₁ ⊆ J' D₂
  hcs : FunSupports (↑sd : Set 𝔸) c
  hcs' : FunSupports (↑sd : Set 𝔸) c'
  hτs : FunSupports (↑sd : Set 𝔸) τ
  hc : ∀ D a p, sd ⊆ D →
    Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
    M.SafeD sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (c a) p
  hc' : ∀ D a p, sd ⊆ D →
    Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A') → (a, p) ∈ J' D →
    M.SafeD sem (fun D => sumPost Set.univ (J' D)) (fun _ => ∅) D (c' a) p
  hτJ : ∀ D a p, (a, p) ∈ J D → (τ a, p) ∈ J' D

section CutBot

variable {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}

/-- The tree `u` is a tree `a`, which returns its results on the left, and goes on at its results on
the right with the loop of `c` cut off after some rounds, and then `⊥`; and `v` is `a`, which goes on
with the loop of `c`. -/
def BotCut (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (u v : Tree (thrSigF 𝔸 Fml S).R Y) : Prop :=
  ∃ (a : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (m : ℕ),
    u = Tree.bind a (Sum.elim Tree.ret (Tree.cutOff c (fun _ => ⊥) m)) ∧
      v = Tree.bind a (Sum.elim Tree.ret (Tree.dagger c))

end CutBot

end Pool

end SSA
