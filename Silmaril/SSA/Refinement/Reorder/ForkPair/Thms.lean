module

public import Silmaril.SSA.Refinement.Reorder.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolLawForkFork.Thms
import Silmaril.Proofs.SSA.Refinement.Reorder.ForkPair

/-!
# Commuting two SC forks on the no-fault domain

**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/refinement.md` §§4.3, 4.12,
revision `865fa836e3bbe72b85a7368a80407a1c2f2f4c3c`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Refinement.Reorder

universe u

open Nom SepAlg Pool NoFault
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

variable {P₁ Q₁ P₂ Q₂ : Fml} {p : Part 𝔸 W Fml}
  {k₁ k₂ : Tree (thrSigF 𝔸 Fml S).R X} {r : 𝔸 → 𝔸 → Tree (thrSigF 𝔸 Fml S).R X}

/-- Additional tests may inspect the entire final pool if they imply that
the joint system has no transition. The known names may change. -/
theorem flip_order (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {tests : Set (Observations.Test 𝔸 S W Fml X)} (disabled : ∀ H ∈ tests, ∀ σ b, H σ b → b)
    {D : Finset 𝔸}
    (hs : NoFault.Domain M sem (fun _ => ∅) D
      (forkN P₁ Q₁ k₁ fun a => forkN P₂ Q₂ k₂ fun b => r a b) p)
    (hs' : NoFault.Domain M sem (fun _ => ∅) D
      (forkN P₂ Q₂ k₂ fun b => forkN P₁ Q₁ k₁ fun a => r a b) p) :
    NoFault.Order M sem tests (fun _ => ∅) D (forkN P₁ Q₁ k₁ fun a => forkN P₂ Q₂ k₂ fun b => r a b)
      (forkN P₂ Q₂ k₂ fun b => forkN P₁ Q₁ k₁ fun a => r a b) p :=
  Proofs.flip_order hW hE hsem disabled hs hs'

/-- Exchange two consecutive forks with independent children and an
arbitrary continuation using both handles. No child termination premise. -/
theorem fork_fork (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸}
    (hs : NoFault.Domain M sem (fun _ => ∅) D
      (forkN P₁ Q₁ k₁ fun a => forkN P₂ Q₂ k₂ fun b => r a b) p)
    (hs' : NoFault.Domain M sem (fun _ => ∅) D
      (forkN P₂ Q₂ k₂ fun b => forkN P₁ Q₁ k₁ fun a => r a b) p) :
    NoFault.EquivS M sem (fun _ => ∅) D (forkN P₁ Q₁ k₁ fun a => forkN P₂ Q₂ k₂ fun b => r a b)
      (forkN P₂ Q₂ k₂ fun b => forkN P₁ Q₁ k₁ fun a => r a b) p :=
  ⟨flip_order hW hE hsem (by rintro _ rfl _ _ h; exact h) hs hs',
    flip_order (r := fun b a => r a b) hW hE hsem (by rintro _ rfl _ _ h; exact h) hs' hs⟩

end SSA.Refinement.Reorder
