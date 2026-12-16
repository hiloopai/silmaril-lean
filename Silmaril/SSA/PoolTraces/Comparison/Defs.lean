module

public import Silmaril.SSA.PoolTraces.Comparison.Choice.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolLoopCong6.Thms

/-! Loops with different state spaces and maps to a common observation type.

Adapted from **Neel Krishnaswami**, *ssa-v2*,
`lean/SSA/Thread/PoolLoopCong4.lean` at
`a71b579832bf8f7b353cd4e1b8583e1b9f59672a`,
`lean/SSA/Thread/PoolUnif2.lean` at
`a71b579832bf8f7b353cd4e1b8583e1b9f59672a`. See `docs/ssa/guides/ssa-pool-comparison.md`. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A A' C Y : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A] [Nominal 𝔸 A']
  [Nominal 𝔸 C] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}

/-- Compare a left state `a` and a right state `b` when `lam a = rho b`.
Both bodies are safe at their invariants. After any number of rounds, their
mapped results are in the pool order. The auxiliary set `K₀` bounds the
choices of left states and lets a named environment resume the left loop. -/
structure MappedLoopHyp (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (JL : Finset 𝔸 → Set (A × Part 𝔸 W Fml)) (JR : Finset 𝔸 → Set (A' × Part 𝔸 W Fml))
    (K₀ : Set (A × Part 𝔸 W Fml)) (sd : Finset 𝔸)
    (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A'))
    (lam : A → C) (rho : A' → C) : Prop where
  /-- (W1) -/
  hW : NomSepAlg.W1 𝔸 W
  /-- the actions keep what persists -/
  hM : ∀ a, M.PersAct a
  /-- the machine is equivariant -/
  hE : M.Equivariant
  /-- the machine invents no name -/
  hI : M.NoInvent
  /-- the formulas are equivariant -/
  hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ)
  /-- more names known keep the invariant of `c` -/
  hJ : ∀ D₁ D₂, D₁ ⊆ D₂ → JL D₁ ⊆ JL D₂
  /-- more names known keep the invariant of `c'` -/
  hJ' : ∀ D₁ D₂, D₁ ⊆ D₂ → JR D₁ ⊆ JR D₂
  /-- the names of `c` -/
  hcs : FunSupports (↑sd : Set 𝔸) c
  /-- the names of `c'` -/
  hcs' : FunSupports (↑sd : Set 𝔸) c'
  /-- the names of `lam` -/
  hlam : FunSupports (↑sd : Set 𝔸) lam
  /-- the names of `rho` -/
  hrho : FunSupports (↑sd : Set 𝔸) rho
  /-- `c` is safe -/
  hc : ∀ D a p, sd ⊆ D →
    Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ JL D →
    M.SafeD sem (fun D => sumPost Set.univ (JL D)) (fun _ => ∅) D (c a) p
  /-- `c'` is safe -/
  hc' : ∀ D b p, sd ⊆ D →
    Supports (↑D : Set 𝔸) (Tree.ret b : Tree (thrSigF 𝔸 Fml S).R A') → (b, p) ∈ JR D →
    M.SafeD sem (fun D => sumPost Set.univ (JR D)) (fun _ => ∅) D (c' b) p
  /-- the names of `K₀` -/
  hK : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ a p, (a, p) ∈ K₀ → (π • a, π • p) ∈ K₀
  /-- the invariant of `c` is in `K₀` -/
  hJK : ∀ D, JL D ⊆ K₀
  /-- in `K₀`, a state has the names of its image and of the part -/
  hN : ∀ a p, (a, p) ∈ K₀ → supp a ⊆ sd ∪ supp (lam a) ∪ supp p
  /-- a state of `K₀` related to a state in the invariant of `c'` is in the invariant of `c` -/
  hKJ : ∀ D a b p, sd ⊆ D → (a, p) ∈ K₀ → (b, p) ∈ JR D → lam a = rho b →
    Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → supp p ⊆ D →
    (a, p) ∈ JL D
  /-- the rounds are in the order, at related states -/
  hle : ∀ (n : ℕ) D a b p, sd ⊆ D →
    Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) →
    Supports (↑D : Set 𝔸) (Tree.ret b : Tree (thrSigF 𝔸 Fml S).R A') → lam a = rho b →
    (a, p) ∈ JL D → (b, p) ∈ JR D →
    Le M sem D (Tree.bind (Tree.rounds c n a) (Tree.rmap lam))
      (Tree.bind (Tree.rounds c' n b) (Tree.rmap rho)) p

/-- Every name in the entry occurs in the parameters, the image of the entry
or the owned part. The map itself may forget names. -/
def KeepsNames (sd : Finset 𝔸) (J₀ : Set (A × Part 𝔸 W Fml)) (τ : A → A') : Prop :=
  ∀ a p, (a, p) ∈ J₀ → supp a ⊆ sd ∪ supp (τ a) ∪ supp p

end Pool

end SSA
