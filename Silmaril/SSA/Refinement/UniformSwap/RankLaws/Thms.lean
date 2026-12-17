module

public import Silmaril.SSA.Refinement.UniformSwap.RankSquare.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolLawForkJoin.Thms
import Silmaril.Proofs.SSA.Refinement.UniformSwap.RankFork

/-!
# An indexed simulation and a concrete thread law

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent refinement §4.14 and
ghost code at `4173ea21042244647d00d42c434f76529d35dc65`.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Sys.MarkRank

variable {Z Z' : Type u}
variable {U : Sys Z} {V : Sys Z'} {s : Z} {t : Z'} {R : ℕ → Z → Z' → Prop} {n : ℕ}

/-- Indexed simulations preserve all the well-founded demands. -/
theorem below_of_isim (sim : U.ISim V R) (h : R n s t) : Below U s V t :=
  Proofs.of_isim sim h

end SSA.Sys.MarkRank

namespace SSA.Pool.UniformSwap

open Sys.MarkRank Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A A' Y Z : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 A] [Nominal 𝔸 A'] [Nominal 𝔸 Y] [Nominal 𝔸 Z] {M : Machine 𝔸 S W}

variable {J : Set (A × Part 𝔸 W Fml)}
  {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)} {sd : Finset 𝔸}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

variable {P Q : Fml} {κs : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R Y}
  {w : Tree (thrSigF 𝔸 Fml S).R Z} {r : Tree (thrSigF 𝔸 Fml S).R Y} {D : Finset 𝔸} {p : Part 𝔸 W Fml}

omit [Nominal 𝔸 Z] in
/-- The contraction direction of the released fork–join law preserves
all ranks. The joined child may itself fork. -/
theorem rank_fork_join (k : Test.{u}) (hc : Tree.ChildStops w)
    (safe : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.bind w fun _ => r) p) :
    RankAt M sem k D (Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κs w r)) (Tree.bind w fun _ => r) p :=
  fun E _ T t o q _ _ h => Sys.MarkRank.below_of_isim (fj_isim hc)
    (FJRel.start (t := t) (E := E) (T := T) (tk := tokOne t o) (out := FMap.empty) (rest := emp)
      (q := q) (Finset.Subset.refl _) safe) k h

omit [Nominal 𝔸 Z] in
/-- The expansion direction of fork–join uses a fresh child ID and
may rename future allocations. Neither side has to terminate. -/
theorem rank_join_fork (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) φ, ∀ p ∈ sem φ, π • p ∈ sem (π • φ))
    (k : Test.{u}) (hc : Tree.ChildStops w)
    (hs : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κs w r)) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.bind w fun _ => r) p) :
    RankAt M sem k D (Tree.bind w fun _ => r) (Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κs w r)) p :=
  Proofs.rank_join_fork hW hE hsem k hc hs hs'

end SSA.Pool.UniformSwap
