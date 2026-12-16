module

public import Silmaril.SSA.LocalDivergence.Stationary.Thms

/-! Finite branching up to fresh names in Neel Krishnaswami's concurrent SSA. -/

@[expose] public section
namespace SSA.LocalDivergence
universe u
open Nom Pool SepAlg
open scoped ProdAlg
variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [Nominal A X]
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]

/-- Finitely many distinct next states of a good, supported pool,
modulo permutations fixing all known names. The state includes the
new set of known names. This is a bound per state, with no uniform
bound on the number of choices or on the number of threads. -/
def FiniteBranching (M : Machine A S W) (sem : F → Set (Part A W F))
    (V : Type u) [Nominal A V] : Prop :=
  ∀ D (σ : Cfg A S W F V) g, Good M sem D σ g → Supports (↑D : Set A) σ → supp g ⊆ D →
    ∃ s : Finset (Finset A × Cfg A S W F V), ∀ t B N σ', Step M sem σ g t B N σ' →
      Disjoint B D → ∃ π : FinPerm A, (∀ x ∈ D, π x = x) ∧
        ((D ∪ N).map π.toEmbedding, π • σ') ∈ s

end SSA.LocalDivergence
