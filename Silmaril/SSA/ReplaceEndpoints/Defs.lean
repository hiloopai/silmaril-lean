module

public import Silmaril.SSA.BaseStructure.Standard.Thms
public import Silmaril.SSA.VectorTypicality.Defs

/-! Neel Krishnaswami's replacement terms, base §§4.1, 4.10 and S7.
See NOTICES/KrishnaswamiSSA for revision 80df7eaef18731316a51ccf036a32b6eb662b033. -/

@[expose] public noncomputable section
namespace SSA.ReplaceEndpoints
open Nom Ref SepAlg
variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
  {S : Sig} {I : Model N S W} {Γ : Ctx S} {A : S.Ty} {l : S.LTy}

/-- The producer exit and the caller's unframed input. -/
abbrev hidden (Q : Assn I (A :: .base I.loc :: Γ)) : Assn I (A :: Γ) :=
  ((Q.ren Ren.swap).and Assn.fresh₂).ex

/-- The specification endpoint of the pinned one-name constructor. -/
abbrev statement (P : Assn I Γ) (Q : Assn I (A :: .base I.loc :: Γ)) (r : RTm I (A :: Γ) l .reg) :
    RTm I Γ l .reg :=
  .exhale .unit P.wk (.new (.inhale A (Q.ren Ren.wk.lift.lift) ((r.ren Ren.wk.lift).ren Ren.wk.lift)))

end SSA.ReplaceEndpoints
