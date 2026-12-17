module

public import Silmaril.SSA.LoopRetraction.Defs
public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.MetaThen.Thms

/-! # Effect annotations for pure projections
See Neel Krishnaswami's *ssa-v2*, equations §4.1 and the loop retraction
in `notes/concurrent/ghost.md` at `aec6fb55`. -/

@[expose] public section

namespace SSA.LoopRetraction

open Designated Designated.Ref SepAlg
open scoped ProdAlg
variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {I : Interpretation A B W} {T : ThrModel I N}

/-- Rules for retyping a pure projection. Both law tables agree on these. -/
def PureRules (_ : Bool) : SSA.Ref.CRuleD16 → Prop
  | .stoup | .fst | .snd | .pair | .top | .lam | .app | .let_ | .letpair | .case
  | .exLab | .abort | .sletReg | .sletLab | .conseq | .subLab | .subEffectReg => True
  | _ => False

end SSA.LoopRetraction
