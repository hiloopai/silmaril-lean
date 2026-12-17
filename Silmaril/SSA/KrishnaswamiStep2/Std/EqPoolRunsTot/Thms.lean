module

public import Silmaril.SSA.KrishnaswamiStep2.Conc.EqPoolRunsTot.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Std.Eff.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/EqPoolRunsTot.lean
   Revision ff77e9047eafd3ef8dc127ac841d28152639861d. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.Vff77e904

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated.SC
open _root_.SSA.Vff77e904.Ref
open _root_.SSA.Designated.SC.Std
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace SC.Std

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- **A region typed in the total mode at an effect with `ro` ends, on the order, at the standard
model.** -/
theorem roEndsTot_std : RoEndsTot (thr 𝔸) (eff 𝔸) :=
  Ref.roEndsTot

end SC.Std

end SSA.Vff77e904
