module

public import Silmaril.SSA.KrishnaswamiLawRuns.Thread.PoolLawRuns.Thms
public import Silmaril.SSA.KrishnaswamiForkRuns.Thread.PoolLawForkForkR.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLawForkRuns.lean
   Revision da05da6f8d7475cbe0d10f7d96104f91d302e04c. See docs/ssa/ssa-v2/comparisons/krishnaswami-fork-runs.md. -/

public section

universe u

namespace SSA

open Nom SepAlg Pool Machine
open scoped Pointwise ProdAlg

namespace LawRuns.SC.Pool.Proofs

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
  {p : Part 𝔸 W Fml}

section ForkFork

variable {P₁ Q₁ P₂ Q₂ : Fml} {k₁ k₂ : Tree (thrSigF 𝔸 Fml S).R X}
  {r : 𝔸 → 𝔸 → Tree (thrSigF 𝔸 Fml S).R X}

theorem LeR.fork_fork_runs (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hv : ValidRuns M sem (fun _ => Set.univ) Sp D
      (forkN P₁ Q₁ k₁ fun a => forkN P₂ Q₂ k₂ fun b => r a b) p)
    (hv' : ValidRuns M sem (fun _ => Set.univ) Sp D
      (forkN P₂ Q₂ k₂ fun b => forkN P₁ Q₁ k₁ fun a => r a b) p) :
    LeR M sem Sp D (forkN P₁ Q₁ k₁ fun a => forkN P₂ Q₂ k₂ fun b => r a b)
      (forkN P₂ Q₂ k₂ fun b => forkN P₁ Q₁ k₁ fun a => r a b) p :=
  LeR.of_pools hW hv hv' fun E _ D₁ q t T o _ _ _ hK hK' hG hG' =>
    have hR := FFRel.start (M := M) (sem := sem) (E := E) (t := t) (P₁ := P₁) (Q₁ := Q₁)
      (P₂ := P₂) (Q₂ := Q₂) (k₁ := k₁) (k₂ := k₂) (r := r)
      (Finset.Subset.refl D₁) (Finset.Subset.refl D₁) hK hG'
    ⟨PoolLe.of_isim_ren hE hsem (ff_isim hW hE hsem hK.env) hK' (fun _ _ _ h => h.same) hR,
      stuck_of_isim_ren hW hE hsem (ff_isim hW hE hsem hK.env)
        (fun _ _ _ h => by
          obtain ⟨π, hπ, e, -⟩ := h.same
          exact ⟨π, hπ, e⟩)
        (fun _ _ _ h hGu _ _ hKv hne hd => h.dead hW hE hsem hK.env hGu hKv hne hd)
        hR hK hK' hG hG'⟩

end ForkFork

end LawRuns.SC.Pool.Proofs

end SSA
