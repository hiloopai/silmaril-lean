module

public import Silmaril.SSA.KrishnaswamiStageOps.RA.Atomic.StageOps.Thms
public import Silmaril.SSA.KrishnaswamiStageClauses.RA.Atomic.Old.Thms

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

/-! ## `cas` -/

/-- The exchange of `cas` at a result: `S` at the success, nothing at a failure. -/
noncomputable def casEx (S : Set (LPart 𝔸 (StW 𝔸 Fam) T.Fml)) :
    Val 𝔸 ⊕ PUnit → Set (LPart 𝔸 (StW 𝔸 Fam) T.Fml)
  | .inl _ => {emp}
  | .inr _ => S

end RAV.Atomic

end SSA.Designated
