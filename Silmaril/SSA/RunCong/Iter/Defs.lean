module

public import Silmaril.SSA.KrishnaswamiErasure.Thread.PoolLeRLoop.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolValidLoop.Thms

/-!
**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/refinement.md` §4.15 row 2,
`212a869c4e9041f8e76f2ae708ad5dfabe25f039`. See `NOTICES/KrishnaswamiSSA`.
Silmaril, 2026-12-17. Run-validity premises for iteration on SC pools.
-/

@[expose] public section

universe u

namespace SSA.Pool

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {A Y : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A] [Nominal 𝔸 Y]

namespace Iter

variable (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
  (J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)) (sd : Finset 𝔸)
  (c c' : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A))

/-- At each supported entry in the invariant, a body is valid on runs.
It can exit on the left or re-establish the invariant on the right. -/
abbrev BodyValid : Prop :=
  ∀ D a p, sd ⊆ D → Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) →
    (a, p) ∈ J D → ValidRuns M sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (c a) p

/-- Compare bodies at the same supported feedback value and part. -/
abbrev BodyLe : Prop :=
  ∀ D a p, sd ⊆ D → Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) →
    (a, p) ∈ J D → LeRet M sem D (c a) (c' a) p

/-- Hypotheses for passing from comparisons of finite rounds to the full loops.
An individual round may itself run forever. -/
structure RoundsHyp : Prop where
  hW : NomSepAlg.W1 𝔸 W
  hM : ∀ a, M.PersAct a
  hE : M.Equivariant
  hI : M.NoInvent
  hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ)
  hJ : ∀ D₁ D₂, D₁ ⊆ D₂ → J D₁ ⊆ J D₂
  hcs : FunSupports (↑sd : Set 𝔸) c
  hcs' : FunSupports (↑sd : Set 𝔸) c'
  hc : BodyValid M sem J sd c
  hc' : BodyValid M sem J sd c'
  /-- At each supported entry, both iteration counts can be made arbitrarily
  large together. They may differ and may depend on the entry. -/
  rounds : ∀ D a p, sd ⊆ D → Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) →
    (a, p) ∈ J D → ∀ ℓ : ℕ, ∃ n m, ℓ ≤ n ∧ ℓ ≤ m ∧
      LeRet M sem D (Tree.rounds c n a) (Tree.rounds c' m a) p

end Iter

end SSA.Pool
