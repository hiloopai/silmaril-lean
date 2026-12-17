module

public import Silmaril.SSA.KrishnaswamiDesignations.Std.Example.Thms
public import Silmaril.SSA.KrishnaswamiLift.Generic.AssnLaws.Thms
public import Silmaril.SSA.KrishnaswamiLift.Generic.OpLift.Thms
public import Silmaril.SSA.KrishnaswamiLift.SC.Std.Defs
import Silmaril.Proofs.SSA.KrishnaswamiLift.SC.Std.Example

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/Example.lean
   Revision 2cf150eaba886f3be0bd3ebb420418dd3dac3aef. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.V2cf150ea.SC.Std

open Designated Designated.Ref Designated.SC Designated.SC.Std Nom SepAlg
open SSA.Std (SBase eff1c9BA eff19BA)
open SSA.V60339516.Ref (CDerOn)
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {Ax : CAx (thr 𝔸)}

/-- The child updates its owned cell. -/
theorem child1_der (μ : Mode) :
    CDerOn (specs 𝔸).lift (eff 𝔸) Ax (fun _ => Vff77e904.Ref.CRule.NoEqEffectA1) (.reg μ
      (.arr .unit ((Designated.Ref.obsA (thr 𝔸) [.unit, Ty.base SBase.loc] 0 ∅).star
        (cellF .z 1).wk.assn) Fx.one)
      child1 ((Designated.Ref.obsA (thr 𝔸) [Ty.base SBase.loc] 0 ∅).star (cellF .z 0).assn) eff1c9BA) :=
  Proofs.child1_der μ

/-- Type the allocation, fork, join, read and deallocation in either mode. -/
theorem prog1_der (μ : Mode) :
    CDerOn (specs 𝔸).lift (eff 𝔸) Ax (fun _ => Vff77e904.Ref.CRule.NoEqEffectA1) (.reg μ
      (.arr (Ty.base SBase.val) ((Designated.Ref.obsA (thr 𝔸) [Ty.base SBase.val] ⊤ ∅).star post1) Fx.one)
      prog1 (Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅) eff19BA) :=
  Proofs.prog1_der μ

end SSA.V2cf150ea.SC.Std
