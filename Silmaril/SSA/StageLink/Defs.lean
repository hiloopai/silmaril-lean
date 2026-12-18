module

public import Silmaril.SSA.Krishnaswami.Thread.PoolLoopCong4.Defs
public import Silmaril.SSA.KrishnaswamiStageInvariant.Thread.PoolLazyS4Inv.Defs

/-!
# Results and continuations of a lazy loop stage

Independent specialization of the relations proposed by Neel Krishnaswami in
*ssa-v2*, `notes/concurrent/refinement.md` §4.15 (d),
revision `b8884ccbb1015da71537e83bd9d5c1c0ff11c642`.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/comparisons/stage-link.md`.
-/

@[expose] public section

universe u

namespace SSA.Pool.StageLink

open Nom
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
  {W Fml A A' Y : Type u} [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 A] [Nominal 𝔸 A'] [Nominal 𝔸 Y]

/-- A round exits, or returns an invariant state at some reservation extending `G`. -/
def Jr (G : Finset 𝔸) (J : Finset 𝔸 → Set (A × Part 𝔸 W Fml))
    (z : Y ⊕ A) (p : Part 𝔸 W Fml) : Prop :=
  ∃ D, G ⊆ D ∧ (z, p) ∈ sumPost Set.univ (J D)

/-- Allowed continuations after reading a round result. The renaming must
fix the permanent names, the *read* result and the part pointwise on their
supports. Names hidden by the reading are free to move. -/
abbrev Rs (G : Finset 𝔸) (J : Finset 𝔸 → Set (A × Part 𝔸 W Fml))
    (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (τ : A → A')
    (z' : Y ⊕ A') (p : Part 𝔸 W Fml) (u : Tree (thrSigF 𝔸 Fml S).R Y) : Prop :=
  SSA.Vcf4d4394.SC.Pool.resLeast G (Sum.map id τ) (Tree.go c) (Jr G J) z' p u

omit [Nominal 𝔸 A] in
/-- Reindex the author's `resLeast` by the public result, as in the stage proposal. -/
theorem Rs.iff_witness {G : Finset 𝔸} {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)}
    {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {τ : A → A'}
    {z' : Y ⊕ A'} {p : Part 𝔸 W Fml} {u : Tree (thrSigF 𝔸 Fml S).R Y} :
    Rs G J c τ z' p u ↔
      ∃ (z : Y ⊕ A) (π : FinPerm 𝔸), Jr G J z p ∧ Sum.map id τ z = z' ∧
        (∀ a ∈ G ∪ supp (𝔸 := 𝔸) z' ∪ supp (𝔸 := 𝔸) p, π a = a) ∧ u = π • Tree.go c z := by
  constructor <;> rintro ⟨z, π, hz, rfl, hπ, hu⟩ <;> exact ⟨z, π, hz, rfl, hπ, hu⟩

end SSA.Pool.StageLink
