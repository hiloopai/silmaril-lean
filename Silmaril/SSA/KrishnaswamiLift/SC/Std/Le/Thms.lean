module

public import Silmaril.SSA.KrishnaswamiStep2.Std.Le.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/Le.lean
   Revision 2cf150eaba886f3be0bd3ebb420418dd3dac3aef. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.V2cf150ea.SC.Std

open Designated Designated.Ref Designated.SC Designated.SC.Std Nom SepAlg
open SSA.Vff77e904.Ref (ChoiceRules)
open SSA.Vff77e904.SC.Std (choiceRules)
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {𝓔 : Vff77e904.Ref.CEffAlg (thr 𝔸)}

/-- The unrestricted rule set supports the choice laws at either flag. -/
theorem choiceRules_all (b : Bool) :
    ChoiceRules (specs 𝔸).lift 𝓔 (ax 𝔸) (fun _ _ => True) b :=
  choiceRules trivial trivial trivial (fun _ _ => trivial) trivial trivial trivial trivial trivial
    trivial trivial trivial

end SSA.V2cf150ea.SC.Std
