module

public import Silmaril.SSA.Krishnaswami599.RA.Atomic.Clauses.Part1.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/Clauses.lean
   Revision 59941fd89ed929b22063cc40433ed7d1e2c1b3ea. See docs/ssa/guides/ssa-krishnaswami-599.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam Fml : Type} [Nominal 𝔸 Fam] [Nominal 𝔸 Fml]

variable (semR : RSem 𝔸 (CMem 𝔸 Fam) Fml) (app : Fam → Val 𝔸 → Fml)

variable {semR app} {X : Type} [Nominal 𝔸 X] {Q : RPostQ 𝔸 (CMem 𝔸 Fam) Fml X}
  {Sp : RPostS 𝔸 (CMem 𝔸 Fam) Fml} {D : Finset 𝔸} {V : RA.View 𝔸} {p : APart 𝔸 Fam Fml}

theorem ASafe599.proof_old {c : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X} (hs : ASafe599 semR app Q Sp D V c p)
    (ho : ∀ (k : Op) (v : (asig 𝔸).Arg (.inr k)) κ, c ≠ Tree.node ⟨.inl (.inr k), v⟩ κ) :
    RSafeDF (machC 𝔸 Fam) semR (ASafe599 semR app) Q Sp D V c p :=
  hs.unfold.old fun k v κ e => by
    cases k with
    | inl k => rfl
    | inr k => exact (ho k v κ e).elim

end Atomic

end RAV

end SSA
