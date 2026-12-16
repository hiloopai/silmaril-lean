module

public import Silmaril.Calculi.CompiledInstitution.Exits.Inlined.Thms
public import Silmaril.SSA.CalculusInstitution.Examples

public section
namespace Silmaril.SSA.CompiledInstitution.Exits.Inlined.Proofs

open CalculusInstitution.Examples (bits bitInterp)

theorem separated :
    bitInterp.interpL (SSA.Rgn.br .z (.pop false .unit) : SSA.Rgn bits [] [.base (), .unit]).tr ≠
    bitInterp.interpL (SSA.Rgn.br .z (.pop true .unit) : SSA.Rgn bits [] [.base (), .unit]).tr := by
  intro h
  let v (p : Bool) : SSA.Tm bits .pure [] (SSA.lty [.base (), .unit]).erase := .inr (.pop p .unit)
  have hv (p : Bool) :
      (SSA.Rgn.br .z (.pop p .unit) : SSA.Rgn bits [] [.base (), .unit]).tr.D = (v p).up := by
    simp [v, SSA.Rgn.tr, SSA.LTm.D, SSA.LTm.proj, SSA.Tm.substTop, SSA.Tm.subst₁, SSA.Tm.subst, SSA.Tm.up,
      SSA.Subst.cons]
  simp only [← SSA.Interp.interp_D_reg, hv, SSA.Interp.interp_up] at h
  simp only [v, SSA.Interp.interpP] at h
  have no : ({Sum.inr false} : Set (Sum (Sum PEmpty PUnit) Bool)) =
    {Sum.inr true} := congrFun h PUnit.unit
  simp at no

end Silmaril.SSA.CompiledInstitution.Exits.Inlined.Proofs
