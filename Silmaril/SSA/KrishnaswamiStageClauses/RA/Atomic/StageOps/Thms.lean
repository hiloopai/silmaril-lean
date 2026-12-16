module

public import Silmaril.SSA.KrishnaswamiStageClauses.RA.Atomic.StageOps.Part1.Thms
import Silmaril.Proofs.SSA.KrishnaswamiStageClauses.RA.Atomic.StageOps.Part2

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/StageOps.lean
   Revision ba3d87698082dbf9c06f1f019977db8371870361. See docs/ssa/ssa-v2/krishnaswami-stage-clauses.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV.Atomic

open _root_.SSA.RAV.Atomic _root_.SSA.RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam : Type} [Nominal 𝔸 Fam]
  {𝒩 : sig.ThrDes} {T : Ref.ThrModel (interp 𝔸 Fam) 𝒩} {app : Fam → Val 𝔸 → T.Fml}

/-- **The clause of `cas`.**  At a failure the exchange is of nothing, so the frame is kept, and
the value seen is one at which the family is satisfiable.  The success is as `xchg`, at the value
compared. -/
theorem aPart_cas
    (happ : ∀ (π : FinPerm 𝔸) (Q : Fam) (v : Val 𝔸), app (π • Q) (π • v) = π • app Q v) :
    (aPart T app).OpXAt (casSpec T app happ) False :=
  proof_aPart_cas happ

end RAV.Atomic

end SSA.Designated
