module

public import Silmaril.SSA.StageLink.Results.Thms
import Silmaril.Proofs.SSA.StageLink.Fresh

/-! Fresh representatives for Neel Krishnaswami's stage link.
See `docs/ssa/ssa-v2/comparisons/stage-link.md`. -/

public section

universe u

namespace SSA.Pool.StageLink

open Nom
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
  {W Fml A A' Y : Type u} [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 A] [Nominal 𝔸 A'] [Nominal 𝔸 Y]

variable {G D : Finset 𝔸} {J₀ : Set (A × Part 𝔸 W Fml)}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {τ : A → A'}
  {z' : Y ⊕ A'} {p : Part 𝔸 W Fml}
  {u : Tree (thrSigF 𝔸 Fml S).R Y}

/-- Exact representatives avoiding any prescribed finite set exist precisely
when the continuation is allowed and the read result and continuation are
supported by the current reservation. The extra names are exactly the
representative's support outside `D`. The invariant holds at the enlarged
reservation. The continuation type need not be nominal. -/
theorem Rs.fresh_iff (hc : FunSupports (↑G : Set 𝔸) c) (ht : FunSupports (↑G : Set 𝔸) τ)
    (hJ : Supports (↑G : Set 𝔸) J₀) (hg : G ⊆ D) (hp : supp (𝔸 := 𝔸) p ⊆ D) :
    (∀ av : Finset 𝔸, ∃ (z : Y ⊕ A) (j : Finset 𝔸),
      Disjoint j (av ∪ D) ∧ j = supp (𝔸 := 𝔸) z \ D ∧ Supports (↑(D ∪ j) : Set 𝔸) z ∧
      (z, p) ∈ sumPost Set.univ (Machine.namesPost J₀ (D ∪ j)) ∧
      Sum.map id τ z = z' ∧ u = Tree.go c z) ↔
    Rs G (Machine.namesPost J₀) c τ z' p u ∧ Supports (↑D : Set 𝔸) z' ∧ Supports (↑D : Set 𝔸) u :=
  Proofs.Rs.fresh_iff hc ht hJ hg hp

end SSA.Pool.StageLink
