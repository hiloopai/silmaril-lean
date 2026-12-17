module

import Silmaril.SSA.RunEffects.DetSeq.Thms
import Silmaril.SSA.KrishnaswamiRunOrder.Std.Example.Thms
import Silmaril.SSA.RunEffectSound.Thms

/-! Feed Neel Krishnaswami's derived write to two labels typed on SC runs.
Only the write needs a derivation. The result promises det and nb in either mode. -/

namespace SSA.RunEffects.DetSeq.Client

open Designated Designated.Ref Designated.SC.Std
open scoped ProdAlg

noncomputable section

private abbrev Γ : Ctx SSA.Std.sigD16 := [Ty.base SSA.Std.SBase.loc]
private abbrev writePre : CAssn (thr ℕ) Γ :=
  (Designated.Ref.obsA (thr ℕ) Γ 0 ∅).star (cellF .z 0).assn
private abbrev writePost : LTyR (thr ℕ).parts Γ (.arr .unit) :=
  .arr .unit ((Designated.Ref.obsA (thr ℕ) (.unit :: Γ) 0 ∅).star (cellF .z 1).wk.assn) Fx.one

private theorem write (μ : Mode) : Reserved.Reg μ writePost child1 writePre Fx.detNb :=
  Reserved.Reg.subEff (δ := SSA.Std.eff1c9BA)
    (Judgment.standard (RunOrder.SC.Std.child1_der (𝔸 := ℕ) μ))
    (Fx.le_iff.mpr fun π tag => Fx.has_both.mpr ⟨tag, Fx.has_one π⟩)

example (μ : Mode) {k l : SSA.Std.sigD16.LTy}
    {K : LTyR (thr ℕ).parts Γ k} {L : LTyR (thr ℕ).parts Γ l}
    {s : CTm (thr ℕ) Γ (Comp.all _) k (.lab (.arr .unit))}
    {t : CTm (thr ℕ) Γ (Comp.all _) l (.lab k)}
    (hs : Reserved.Lab μ K s writePost) (ht : Reserved.Lab μ L t K) :
    Reserved.Reg μ L (.slet (.slet t s) child1) writePre Fx.detNb :=
  sletReg SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16 standard
    (sletLab SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16 standard ht hs)
    (write μ)

-- The earlier per-tree rule accepts the new model law directly.
example {l : SSA.Std.sigD16.LTy} {L : LTyR (thr ℕ).parts Γ l}
    {t : CTm (thr ℕ) Γ (Comp.all _) l (.lab (.arr .unit))}
    (ht : Reserved.Lab .part L t writePost) :
    Reserved.Reg .part L (.slet t child1) writePre Fx.detNb :=
  Judgment.sletReg SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16
    (fun π _ _ => standard_bindLaw π _ _) ht (write .part)

end
end SSA.RunEffects.DetSeq.Client
