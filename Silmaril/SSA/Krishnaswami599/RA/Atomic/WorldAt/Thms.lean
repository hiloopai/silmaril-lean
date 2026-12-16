module

public import Silmaril.SSA.Krishnaswami599.RA.Atomic.WorldAt.Part1.Thms
import Silmaril.Proofs.SSA.Krishnaswami599.RA.Atomic.WorldAt.Part2

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/WorldAt.lean
   Revision 59941fd89ed929b22063cc40433ed7d1e2c1b3ea. See docs/ssa/guides/ssa-krishnaswami-599.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam Fml : Type} [Nominal 𝔸 Fam] [Nominal 𝔸 Fml]

variable (semR : RSem 𝔸 (CMem 𝔸 Fam) Fml) (app : Fam → Val 𝔸 → Fml)

variable {semR app}

variable {D : Finset 𝔸} {V : RA.View 𝔸} {p x G Gx z : APart 𝔸 Fam Fml}

variable {X : Type} [Nominal 𝔸 X]

variable {Qm : RPostQ 𝔸 (CMem 𝔸 Fam) Fml X} {Spm : RPostS 𝔸 (CMem 𝔸 Fam) Fml}
  {g : APart 𝔸 Fam Fml} {σ : St 𝔸 (asig 𝔸) X} {𝒱 : Views 𝔸} {m m' : Mem 𝔸}
  {d : WData 𝔸 (asig 𝔸) (CMem 𝔸 Fam) Fml X}

/-- **A closed program that is RA-safe has no run that faults.**  The program is safe with the part
`p`, beside a part `g` of the environment; the whole has no cell of an atomic location, no handle
and no lock. -/
theorem aSafe_not_faults [Nonempty Fml] (hQm : ∀ D₁ D₂, D₁ ⊆ D₂ → Qm D₁ ⊆ Qm D₂)
    (hSpm : ∀ D₁ D₂, D₁ ⊆ D₂ → Spm D₁ ⊆ Spm D₂)
    {c : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X} (hs : ASafe599 semR app Qm Spm D V c p)
    (hj : Join p g z) (hcell : z.1.2 = FMap.empty) (hh : z.2.1 = FMap.empty)
    (hl : z.2.2.1 = FMap.empty) (hz : supp (𝔸 := 𝔸) z ⊆ D) :
    ¬ RPoolFaults (mach 𝔸) (St.init (Tree.forget c), Views.init V) z.1.1 :=
  proof_aSafe_not_faults hQm hSpm hs hj hcell hh hl hz

end Atomic

end RAV

end SSA
