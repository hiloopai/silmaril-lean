module

public import Silmaril.SSA.RunCong.Iter.Defs
import Silmaril.Proofs.SSA.RunCong.Iter.Loop
import Silmaril.Proofs.SSA.RunCong.Iter.Rounds
import Silmaril.Proofs.SSA.RunCong.Iter.Body

/-!
**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/refinement.md` §4.15 row 2,
`212a869c4e9041f8e76f2ae708ad5dfabe25f039`. See `NOTICES/KrishnaswamiSSA`.
Silmaril, 2026-12-17. Iteration for the SC order on runs.
-/

public section

universe u

namespace SSA.Pool

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {A Y : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A] [Nominal 𝔸 Y]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {sd : Finset 𝔸}
  {c c' : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}

variable {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml}

/-- Run validity of an arbitrary finite number of rounds, preserving the
feedback invariant at the names known on return. -/
theorem Iter.BodyValid.rounds (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hJ : ∀ D₁ D₂, D₁ ⊆ D₂ → J D₁ ⊆ J D₂) (hcs : FunSupports (↑sd : Set 𝔸) c)
    (hc : Iter.BodyValid M sem J sd c) (n : ℕ) : Iter.BodyValid M sem J sd (Tree.rounds c n) :=
  Iter.Proofs.valid_rounds hW hM hE hI hsem hJ hcs hc n

/-- Cofinal comparisons of rounds imply the full SC order on returning
loops. Counts may differ between the two sides and between entries. -/
theorem LeRet.dagger_of_rounds_runs (H : Iter.RoundsHyp M sem J sd c c')
    (hsd : sd ⊆ D) (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A))
    (hm : (a, p) ∈ J D) : LeRet M sem D (Tree.dagger c a) (Tree.dagger c' a) p :=
  Iter.Proofs.of_rounds H hsd ha hm

variable (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
  (hI : M.NoInvent)
  (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
  (hJ : ∀ D₁ D₂, D₁ ⊆ D₂ → J D₁ ⊆ J D₂)
  (hcs : FunSupports (↑sd : Set 𝔸) c) (hcs' : FunSupports (↑sd : Set 𝔸) c')
  (hc : Iter.BodyValid M sem J sd c) (hc' : Iter.BodyValid M sem J sd c')

include hW hM hE hI hsem hcs hcs' hc hc'

/-- Comparing bodies lifts to comparing any fixed number of rounds.
This step needs no growth assumption on the invariant. -/
theorem Iter.BodyLe.rounds (hle : Iter.BodyLe M sem J sd c c') (n : ℕ) :
    Iter.BodyLe M sem J sd (Tree.rounds c n) (Tree.rounds c' n) :=
  Iter.Proofs.rounds hW hM hE hI hsem hcs hcs' hc hc' hle n

/-- The invariant need not grow. Use its upward closure from supported
entries only. Each feedback on a run qualifies at the point of return. -/
theorem LeRet.dagger_of_body_runs (hle : Iter.BodyLe M sem J sd c c')
    {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml}
    (hsd : sd ⊆ D) (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A))
    (hm : (a, p) ∈ J D) : LeRet M sem D (Tree.dagger c a) (Tree.dagger c' a) p :=
  Iter.Proofs.without_growth hW hM hE hI hsem hcs hcs' hc hc'
    (Iter.BodyLe.rounds hW hM hE hI hsem hcs hcs' hc hc' hle) hsd ha hm

include hJ

/-- Stage 2 iteration. Comparing arbitrary valid bodies on the common
feedback invariant gives the full five-clause order on their loops. -/
theorem LeRet.dagger_runs (hle : Iter.BodyLe M sem J sd c c')
    {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml}
    (hsd : sd ⊆ D) (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A))
    (hm : (a, p) ∈ J D) : LeRet M sem D (Tree.dagger c a) (Tree.dagger c' a) p :=
  LeRet.dagger_of_rounds_runs
    (Iter.Proofs.from_bodies hW hM hE hI hsem hJ hcs hcs' hc hc' hle) hsd ha hm

/-- Mutual refinement through the same feedback invariant. -/
theorem EquivRet.dagger_runs
    (heq : ∀ D a p, sd ⊆ D → Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) →
      (a, p) ∈ J D → EquivRet M sem D (c a) (c' a) p)
    {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml}
    (hsd : sd ⊆ D) (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A))
    (hm : (a, p) ∈ J D) : EquivRet M sem D (Tree.dagger c a) (Tree.dagger c' a) p :=
  ⟨LeRet.dagger_runs hW hM hE hI hsem hJ hcs hcs' hc hc' (fun _ _ _ x y z => (heq _ _ _ x y z).1) hsd ha hm,
   LeRet.dagger_runs hW hM hE hI hsem hJ hcs' hcs hc' hc (fun _ _ _ x y z => (heq _ _ _ x y z).2) hsd ha hm⟩

end SSA.Pool
