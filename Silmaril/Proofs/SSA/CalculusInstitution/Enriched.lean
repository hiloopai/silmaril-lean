module

public import Silmaril.SSA.CalculusInstitution.Enriched
public import Silmaril.SSA.Krishnaswami.Trans.Fragments.Thms

public section

namespace Silmaril.Proofs.SSA.CalculusInstitution.Enriched

open CategoryTheory _root_.SSA Silmaril.SSA.CalculusInstitution
open Silmaril.SSA.CalculusInstitution.Enriched

universe v u

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
  {M : ElgotModel V} {S T : Sig}

theorem restrict_dual (f : SigMap S T) (I : EEC.Interp T M) :
    (restrict f I).dual = restrict f I.dual :=
  EEC.Interp.ext_heq rfl
    (fun x => ((restrict f I).dual_pop x).heq.trans ((restrict_pop f I x).trans
      (((I.dual_pop _).heq.symm).trans (restrict_pop f I.dual x).symm)))
    (fun x => ((restrict f I).dual_eopD x).heq.trans ((restrict_L f I x).trans
      (((I.dual_eopD _).heq.symm).trans (restrict_D f I.dual x).symm)))
    (fun x => ((restrict f I).dual_eopL x).heq.trans ((restrict_D f I x).trans
      (((I.dual_eopL _).heq.symm).trans (restrict_L f I.dual x).symm)))

theorem restrict_direct (f : SigMap S T) (I : EEC.Interp T M) :
    (restrict f I).toD = Freyd.restrict f I.toD :=
  Freyd.interp_ext rfl
    (fun x => ((restrict f I).toD_pop_heq x).symm.trans ((restrict_pop f I x).trans
      ((I.toD_pop_heq _).trans (Freyd.restrict_pop f I.toD x).symm)))
    (fun x => ((restrict f I).toD_eop_heq x).symm.trans ((restrict_D f I x).trans
      ((I.toD_eop_heq _).trans (Freyd.restrict_eop f I.toD x).symm)))

theorem restrict_label (f : SigMap S T) (I : EEC.Interp T M) :
    (restrict f I).toL = Freyd.restrict f I.toL :=
  Freyd.interp_ext rfl
    (fun x => ((restrict f I).toD_pop_heq x).symm.trans ((restrict_pop f I x).trans
      ((I.toD_pop_heq _).trans (Freyd.restrict_pop f I.toL x).symm)))
    (fun x => ((restrict f I).toL_eop_heq x).symm.trans ((restrict_L f I x).trans
      ((I.toL_eop_heq _).trans (Freyd.restrict_eop f I.toL x).symm)))

theorem kform_iff (I : EEC.Interp S M) {Γ : Ctx S} {L : S.LTy} {P : S.CTy}
    (t s : LTm S Γ L P) :
    I.interpC t.toCmp = I.interpC s.toCmp ↔ I.kform L P t.toCmp = I.kform L P s.toCmp := by
  cases P with
  | lab N =>
    let a := I.lab (EEC.ofLTy N)
    let b := I.lab (EEC.ofLTy L)
    exact ⟨congrArg (SSA.Model.toK (M := M.toModel.dual) a b),
      fun h => SSA.Model.toK_injective (M := M.toModel.dual) a b h⟩
  | reg =>
    let b := I.lab (EEC.ofLTy L)
    exact ⟨congrArg (SSA.Model.toK₀ (M := M.toModel.dual) b),
      fun h => SSA.Model.toK₀_injective (M := M.toModel.dual) b h⟩

end Silmaril.Proofs.SSA.CalculusInstitution.Enriched
