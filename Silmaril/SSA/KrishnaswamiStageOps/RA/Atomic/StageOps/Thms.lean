module

public import Silmaril.SSA.KrishnaswamiStageOps.RA.Atomic.StageOps.Part1.Thms
import Silmaril.Proofs.SSA.KrishnaswamiStageOps.RA.Atomic.StageOps.Part2

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/StageOps.lean
   Revision e12336bd2bf1086fc0c25a4b0fdf748215ba19a5. See docs/ssa/ssa-v2/krishnaswami-stage-ops.md. -/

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

/-- **The clause of `xchg`.**  The frame with `Q(x)` gives `Q(w')` and the rest: so the part with
the part of the message read splits into a part of `Q(w')`, current at the view of the new
message, and a part that has the cell and the rest. -/
theorem aPart_xchg
    (happ : ∀ (π : FinPerm 𝔸) (Q : Fam) (v : Val 𝔸), app (π • Q) (π • v) = π • app Q v) :
    (aPart T app).OpXAt (xchgSpec T app happ) False :=
  proof_aPart_xchg happ

end RAV.Atomic

end SSA.Designated
