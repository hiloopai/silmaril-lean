module

import Silmaril.SSA.Krishnaswami9BA.Thms

/-! Ordinary imports of Neel Krishnaswami's SSA proofs at 9ba67f0. -/

open SSA
open scoped ProdAlg

example {E E' : ESig} (h : ESig.Hom E E') {Γ : Ctx E.sig}
    {L : E.sig.LTy} {P : E.sig.CTy} {e e' : E.Tm Γ L P}
    (p : E.Eqv e e') : E'.Eqv (h.map e) (h.map e') :=
  h.eqv p

example (g : Heap ℤ) :
    ¬ (Std.modelD16 ℤ).M.withSched.Blocked (Std.run29BA (𝔸 := ℤ)) g :=
  (Std.prog2_runs9BA g).2.2

example : ¬ Ref.CUnitReg .nb (Std.dlProg (𝔸 := ℤ)) (Ref.obsAD16 (Std.thrD16 ℤ) [] ⊤ ∅) :=
  Std.n3.2.1

example : Ref.CEqReg9BA (Std.poolEqD16 ℤ) Std.ltyTop
    (Ref.CTm9BA.choice Std.lockL Std.lockLR) Std.lockLR Ref.AssnD16.top :=
  Std.lockL_le_pool_not_teq.1

#check RAV.Atomic.no_lost_update
#check PErases.out_eq
#check Ref.CDer9BA.fix_pair_meet
#check RAV.outR_er_std
#check RAV.run_tripleTotal_er_std
#check RAV.run_tripleTotal_stdB387
