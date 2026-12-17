module

public import Silmaril.SSA.KrishnaswamiLift.Generic.AssnLaws.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Std.LeTEq.Thms
public import Silmaril.SSA.KrishnaswamiLift.SC.Std.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/LeTEq.lean
   Revision 2cf150eaba886f3be0bd3ebb420418dd3dac3aef. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.V2cf150ea.SC.Std

open Designated Designated.Ref Designated.SC Designated.SC.Std Nom SepAlg
open _root_.SSA.Std (SBase)
open _root_.SSA.V60339516.Ref (CDerOn)
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem exitL_der (P : CAssn (thr 𝔸) [Ty.base SBase.lck]) :
    CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) (fun _ => Vff77e904.Ref.CRule.NoDetA1)
      (.reg .part (ltyTop (𝔸 := 𝔸)).wk exitL P Fx.one) := by
  unfold ltyTop exitL
  exact V2cf150ea.Ref.CDerOn.exit (fun _ h => h.1) .part _ (Fx.le_refl _) fun _ _ _ => trivial

theorem exitR_der (P : CAssn (thr 𝔸) [Ty.base SBase.lck]) :
    CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) (fun _ => Vff77e904.Ref.CRule.NoDetA1)
      (.reg .part (ltyTop (𝔸 := 𝔸)).wk exitR P Fx.one) := by
  unfold ltyTop exitR
  exact V2cf150ea.Ref.CDerOn.exit (fun _ h => h.1) .part _ (Fx.le_refl _) fun _ _ _ => trivial

end SSA.V2cf150ea.SC.Std
