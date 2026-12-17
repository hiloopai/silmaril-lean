module

public import Silmaril.SSA.CASWorldBridge.Defs
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Valid.Thms
import Silmaril.Proofs.SSA.CASWorldBridge.Runs

public section
namespace SSA.CASWorldBridge.Proofs

open Nom SepAlg RAV
open scoped ProdAlg
open _root_.SSA.Designated.SC _root_.SSA.Designated.Ref

variable {A : Type} [DecidableEq A] [Infinite A] {L : Sig} {Δ : L.BaseDes} {N : L.ThrDes}
  {W B : Type} [NomSepAlg A W] [NomSepAlg A B]
  {I : Model A Δ W} {T : ThrModel I.toInterpretation N}
  {l : L.LTy}

theorem typed_closed (R : Over I.Mt B) {r : CTm T [] .nil l .reg} {K : LTyR T.parts [] l}
    {P : CAssn T []} (valid : CValidReg K r P) {f : T.Fml} (he : emp ∈ T.sem f)
    {k G m n : B} {v : RA.View A} {o : Obs}
    (pre : (((R.erase k, emp), o) : LPart A W T.Fml) ∈ P.sat PUnit.unit)
    (hj : Join k G m) (hv : R.Cur v k) {c : St A I.sig (I.lab l) × Views A}
    (hr : RPoolReaches R.MR (St.init (Tree.forget (r.den PUnit.unit)), Views.init v) m c n) :
    Paired R T.sem (postD K PUnit.unit o) f G c n := by
  let γ : I.env [] := PUnit.unit
  let p : Part A W T.Fml := (R.erase k, emp)
  have safe := valid γ (p, o) pre (supp γ ∪ supp p) Finset.subset_union_left Finset.subset_union_right
  refine closed T.sem_smul ?_ he safe hj hv hr
  rintro π y ⟨O, hy⟩
  exact ⟨O, LTyR.at_smul_mem π K γ y.1 _ hy⟩

end SSA.CASWorldBridge.Proofs
