module

import Silmaril.SSA.KrishnaswamiSoundOrderEq.Thms
import Silmaril.SSA.RunEffects.DetLoop.Thms
meta import Lean.Elab.Command

/-!
# Apply Neel Krishnaswami's L22 in both modes

Erase the guarantees on a pair projection. Transfer them back from
the input label by the projection equation. Then do the same for
the regions obtained by applying these labels to unit.
-/

namespace SSA.SoundOrderEqClient

open Designated Designated.Ref Designated.SC Designated.SC.Std
open scoped ProdAlg

noncomputable section

private abbrev T := thr ℕ
private abbrev k : SSA.Std.sigD16.LTy := .arr .unit
private def L : LTyR T.parts [] k := .arr .unit .top Fx.one
private def input : CTm T [] .nil k (.lab k) := .stoup
private def receiver : CTm T [] .nil k (.lab k) := .fst (.pair input input)

private abbrev R (_ : Bool) (r : SSA.Ref.CRuleD16) := r ≠ .roInv
private abbrev Der := RunOrder.Ref.CDerOn (specs ℕ).lift (eff ℕ) (ax ℕ) R

private theorem donor (μ : Mode) : Der (.lab μ L input L) := .stoup (by decide) μ

private theorem projection (μ : Mode) : Der (.lab μ L receiver L) :=
  .fst (by decide) μ (.pair (by decide) μ (donor μ) (donor μ))

private theorem erased (μ : Mode) : Der (.lab μ L receiver (L.set Fx.none)) :=
  .subLab (by decide) μ (projection μ) (SubD.set_none L)

private theorem equation : Der (.eqLab false L receiver input L) :=
  .andBeta1 (by decide) (projection .part) (donor .part)

private theorem labels (μ : Mode) : Der (.lab μ L receiver L) :=
  .eqEffectLab (by decide) μ (erased μ) rfl equation (donor .part)

private theorem regions (μ : Mode) : Der (.reg μ L (.app receiver .unit) (Assn.top.subst .unit) Fx.one) :=
  .eqEffectReg (by decide) μ (.app (ε := Fx.none) (by decide) μ (erased μ) .unit (Fx.le_refl _))
    (.congApp (by decide) equation .unit)
    (.app (by decide) .part (donor .part) .unit (Fx.le_refl _))

example (μ : Mode) :
    CEffLabR L receiver L ∧ CEffRegR L (.app receiver .unit) (Assn.top.subst .unit) Fx.one := by
  have seq : DetSeq T := RunEffects.DetSeq.standard
  have loop : DetLoop T := RunEffects.DetLoop.standard
  have noInv : ∀ b, ¬ R b .roInv := fun _ no => no rfl
  exact ⟨SSA.SC.Std.CDerOn.lab_effR_eq_std seq loop noInv (labels μ),
    SSA.SC.Std.CDerOn.reg_effR_eq_std seq loop noInv (regions μ)⟩

end
end SSA.SoundOrderEqClient

-- Check the original spellings and the defining headers through an ordinary import.
open Lean in
run_cmd do
  let env ← getEnv
  let groups : List (Name × Name × Name × List Name) := [
    (`Conc, `SSA.Ref.CDerOn, `SSA.RunOrder.Ref.CDerOn,
      [`effR_eq, `reg_effR_eq, `lab_effR_eq]),
    (`Std, `SSA.SC.Std.CDerOn, `SSA.Designated.SC.Std.CDerOn,
      [`effR_eq_std, `reg_effR_eq_std, `lab_effR_eq_std, `effR_part_std, `effR_agree_std])]
  for (area, src, dst, names) in groups do
    let owner := `Silmaril.SSA.KrishnaswamiSoundOrderEq ++ area ++ `SoundOrderEq.Thms
    for name in names do
      let ident := src ++ name
      let n ← Elab.Command.liftCoreM <| realizeGlobalConstNoOverload (mkIdent ident)
      unless n == dst ++ name do throwError "{ident} resolves to {n}"
      let some idx := env.getModuleIdxFor? n | throwError "Missing theorem {n}"
      unless env.header.moduleNames[idx.toNat]! == owner do throwError "{n} is outside {owner}"
