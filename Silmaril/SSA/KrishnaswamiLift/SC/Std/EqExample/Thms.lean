module

public import Silmaril.SSA.KrishnaswamiLift.SC.Std.Defs
public import Silmaril.SSA.KrishnaswamiPartialRo.Conc.SafetySound.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Std.EqExample.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/EqExample.lean
   Revision 2cf150eaba886f3be0bd3ebb420418dd3dac3aef. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.V2cf150ea.SC.Std

open Designated Designated.Ref Designated.SC Designated.SC.Std Nom SepAlg
open SSA.V60339516.Ref (CDerOn)
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- Type the deallocation and constant exit. -/
theorem freeExit_der :
    CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) (fun _ => Vff77e904.Ref.CRule.NoDetRoA1)
      (.reg .part (lty7 (𝔸 := 𝔸)).wk freeExit mid7 (Fx.both Fx.detNb Fx.one)) :=
  V60339516.Ref.CDerOn.ofPrevious (fun h => h.2 rfl) Vff77e904.SC.Std.freeExit_der

/-- Type the read followed by deallocation and exit. -/
theorem readFree_der :
    CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) (fun _ => Vff77e904.Ref.CRule.NoDetRoA1)
      (.reg .part (lty7 (𝔸 := 𝔸)).wk readFree mid7
        (Fx.both Fx.one (Fx.both Fx.detNb Fx.one))) :=
  V60339516.Ref.CDerOn.ofPrevious (fun h => h.2 rfl) Vff77e904.SC.Std.readFree_der

/-- Type the heap program after eliminating the read. -/
theorem prog3'_der :
    CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) (fun _ => Vff77e904.Ref.CRule.NoDetRoA1)
      (.reg .part lty7 prog3' (Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅)
        (Fx.both Fx.detNb (Fx.both Fx.detNb Fx.one))) :=
  V60339516.Ref.CDerOn.ofPrevious (fun h => h.2 rfl) Vff77e904.SC.Std.prog3'_der

/-- Type the constant exit at seven. -/
theorem exit7_der :
    CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) (fun _ => Vff77e904.Ref.CRule.NoDetRoA1)
      (.reg .part lty7 exit7 (Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅) Fx.one) :=
  V60339516.Ref.CDerOn.ofPrevious (fun h => h.2 rfl) Vff77e904.SC.Std.exit7_der

end SSA.V2cf150ea.SC.Std
