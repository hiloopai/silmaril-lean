module

public import Silmaril.SSA.KrishnaswamiStageOps.Thread.PoolLawDetachR.Thms
public import Silmaril.SSA.KrishnaswamiLawRuns.Thread.PoolLawDetach.Thms
public import Silmaril.SSA.KrishnaswamiLawRuns.Thread.PoolLawDetachFork.Thms
import Silmaril.Proofs.SSA.KrishnaswamiLawRuns.Thread.PoolLawDetachR

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLawDetachR.lean
   Revision 85c8a51549491e30ec0193ed6b5333229ba071b8. See docs/ssa/ssa-v2/comparisons/krishnaswami-law-runs.md. -/

public section

universe u

namespace SSA

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

namespace LawRuns.SC.Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {t a : 𝔸}

section Node

variable {k : ThrKind.{u}} {v : (thrSigF 𝔸 Fml S).Arg (.inr k)}
  {κ κ' : (thrSigF 𝔸 Fml S).R ⟨.inr k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

/-- Compare both orders of detach and a table node on runs, given threadwise safety. -/
theorem EquivR.detach_past (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂)
    {D : Finset 𝔸} (hk : k ≠ .fork) (hk' : k ≠ .stop)
    (hs : M.SafeDRev sem (fun _ => Set.univ) Sp D (detachN a (Tree.node ⟨.inr k, v⟩ κ)) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) Sp D
      (Tree.node ⟨.inr k, v⟩ fun x => detachN a (κ x)) p) :
    EquivR M sem Sp D (detachN a (Tree.node ⟨.inr k, v⟩ κ))
      (Tree.node ⟨.inr k, v⟩ fun x => detachN a (κ x)) p :=
  Proofs.EquivR.detach_past hW hE hsem hSp hk hk' hs hs'

end Node

section Fork

variable {P Qf : Fml}
  {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, Qf)⟩ → Tree (thrSigF 𝔸 Fml S).R X}
  {p : Part 𝔸 W Fml}

/-- Compare detach before fork with detach in the parent branch, given threadwise safety. -/
theorem EquivR.detach_fork (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂)
    {D : Finset 𝔸}
    (hs : M.SafeDRev sem (fun _ => Set.univ) Sp D
      (detachN a (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ)) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) Sp D
      (Tree.node ⟨.inr .fork, (P, Qf)⟩ (detachK a κ)) p) :
    EquivR M sem Sp D (detachN a (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ))
      (Tree.node ⟨.inr .fork, (P, Qf)⟩ (detachK a κ)) p :=
  Proofs.EquivR.detach_fork hW hE hsem hSp hs hs'

end Fork

end LawRuns.SC.Pool

end SSA

namespace SSA.SC.Pool.EquivR
export _root_.SSA.LawRuns.SC.Pool.EquivR (detach_past detach_fork)
end SSA.SC.Pool.EquivR
