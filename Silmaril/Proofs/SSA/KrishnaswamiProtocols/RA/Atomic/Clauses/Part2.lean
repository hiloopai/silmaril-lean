module

public import Silmaril.SSA.KrishnaswamiProtocols.RA.Atomic.Clauses.Part1.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/Clauses.lean
   Revision 1e57f9a6d08ccf249e943f48566cb0243248574f. See docs/ssa/ssa-v2/krishnaswami-protocols.md. -/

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

theorem Protocols.ASafe.proof_old {c : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X} (hs : Protocols.ASafe semR app Q Sp D V c p)
    (ho : ∀ (k : Op) (v : (asig 𝔸).Arg (.inr k)) κ, c ≠ Tree.node ⟨.inl (.inr k), v⟩ κ) :
    RSafeDF (machC 𝔸 Fam) semR (Protocols.ASafe semR app) Q Sp D V c p :=
  hs.unfold.old fun k v κ e => by
    cases k with
    | inl k => rfl
    | inr k => exact (ho k v κ e).elim

end Atomic

end RAV

end SSA
