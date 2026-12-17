module

public import Silmaril.SSA.KrishnaswamiLoopRuns.Thread.PoolLoopCong6.Thms
public import Silmaril.SSA.RunCong.Interface.PoolLeRLoopRuns.Thms
import Silmaril.Proofs.SSA.KrishnaswamiLoopRuns.Thread.PoolLeRLoopRuns

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLeRLoopRuns.lean
   Revision 5681a2c5c2862dfde90b9e54086289850220bc8f.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-loop-runs.md. -/

/-! Krishnaswami’s SC loop congruences for a common growing invariant. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A Y : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A] [Nominal 𝔸 Y]
  {M : Machine 𝔸 S W} {c c' : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {sd : Finset 𝔸} {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)}

section Loop

variable (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant) (hI : M.NoInvent)
  (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
  (hJ : ∀ D₁ D₂, D₁ ⊆ D₂ → J D₁ ⊆ J D₂)
  (hcs : FunSupports (↑sd : Set 𝔸) c) (hcs' : FunSupports (↑sd : Set 𝔸) c')
  (hc : ∀ D a p, sd ⊆ D →
    Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
    ValidRuns M sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (c a) p)
  (hc' : ∀ D a p, sd ⊆ D →
    Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
    ValidRuns M sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (c' a) p)
  (hle : ∀ D a p, sd ⊆ D →
    Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
    LeRet M sem D (c a) (c' a) p)

include hW hM hE hI hsem hJ hcs hcs' hc hc' hle

/-- Identity feedback maps and a common invariant discharge the representation conditions. -/
theorem LoopHypRuns.same_runs : LoopHypRuns M sem J J Set.univ sd c c' id id :=
  LoopHypRuns.proof_lr_same_runs hW hM hE hI hsem hJ hcs hcs' hc hc' hle

/-- Transfer divergence at a given observer state and infinitely many marked moves. -/
theorem ShowsInfS.dagger_runs {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    ShowsInfS M sem (fun _ => ∅) D (Tree.dagger c a) (Tree.dagger c' a) p :=
  ShowsInfS.proof_lr_dagger_runs hW hM hE hI hsem hJ hcs hcs' hc hc' hle hsd ha hm

/-- Pointwise refinement of the run-valid bodies lifts to the five observations of the loops. -/
theorem LeRet.dagger_runs {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    LeRet M sem D (Tree.dagger c a) (Tree.dagger c' a) p :=
  LeRet.proof_lr_dagger_runs hW hM hE hI hsem hJ hcs hcs' hc hc' hle hsd ha hm

end Loop

/-- The mutual version of `LeRet.dagger_runs`. -/
theorem EquivRet.dagger_runs (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hJ : ∀ D₁ D₂, D₁ ⊆ D₂ → J D₁ ⊆ J D₂)
    (hcs : FunSupports (↑sd : Set 𝔸) c) (hcs' : FunSupports (↑sd : Set 𝔸) c')
    (hc : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      ValidRuns M sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (c a) p)
    (hc' : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      ValidRuns M sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (c' a) p)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      EquivRet M sem D (c a) (c' a) p)
    {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    EquivRet M sem D (Tree.dagger c a) (Tree.dagger c' a) p :=
  EquivRet.proof_lr_dagger_runs hW hM hE hI hsem hJ hcs hcs' hc hc' hle hsd ha hm

end Pool

end SSA

namespace SSA.SC.Pool.LoopHypRuns
export _root_.SSA.Pool.LoopHypRuns (same_runs)
end SSA.SC.Pool.LoopHypRuns

namespace SSA.SC.Pool.ShowsInfS
export _root_.SSA.Pool.ShowsInfS (dagger_runs)
end SSA.SC.Pool.ShowsInfS

namespace SSA.SC.Pool.LeRet
export _root_.SSA.Pool.LeRet (dagger_runs)
end SSA.SC.Pool.LeRet

namespace SSA.SC.Pool.EquivRet
export _root_.SSA.Pool.EquivRet (dagger_runs)
end SSA.SC.Pool.EquivRet
