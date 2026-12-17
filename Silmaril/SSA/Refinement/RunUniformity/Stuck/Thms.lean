module

public import Silmaril.SSA.KrishnaswamiPoolContexts.Thread.PoolUnifR.Thms
import Silmaril.Proofs.SSA.Refinement.RunUniformity.Stuck

/-!
# Uniformity and the fifth observation

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6, refinement §4.14
and ghost code, “`fix-unif` and `fix-sim` on the order on runs”, revision
`aec6fb553e800aebde68380dab7b86ef6da49fba`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Pool.RunUniformity

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A A' Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}

variable {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)}
  {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)} {sd : Finset 𝔸}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

variable (H : UnifHypRev M sem J J' sd c c' τ)
    (step : ∀ D a p, sd ⊆ D → Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) →
      (a, p) ∈ J D → LeRet M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p)
    {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml}
    (hd : sd ⊆ D) (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A))
    (hx : (a, p) ∈ J D)

include H step hd ha hx

/-- A one-way round comparison on runs transfers joint deadlock at
every observer endpoint, even when the map loses names. -/
theorem stuck_forward :
    ShowsStuckS M sem (fun _ => ∅) D (Tree.dagger c a) (Tree.dagger c' (τ a)) p :=
  Proofs.stuck_forward H step hd ha hx

/-- With a forward square on runs, forward comparison of these loops
on runs is equivalent to comparison for the four older tests. -/
theorem forward_iff :
    LeRet M sem D (Tree.dagger c a) (Tree.dagger c' (τ a)) p ↔
      LeRev M sem D (Tree.dagger c a) (Tree.dagger c' (τ a)) p :=
  Proofs.forward_iff H step hd ha hx

end SSA.Pool.RunUniformity
