module

public import Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Copy.Defs

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Copy.Proofs

open _root_.SSA _root_.SSA.Std _root_.SSA.Ref _root_.SSA.Nom _root_.SSA.SepAlg
open Silmaril.X86.MemoryModel.Tso (Byte)
open scoped ProdAlg
noncomputable section

variable {Γ : Ctx sig} {l : Vars Γ} {j : Job} {n : Nat}

private abbrev Loc (Γ : Ctx sig) := Var Γ (.base SBase.loc)

private theorem reply_entails (y : Loc Γ) (v : Nat) :
    ((liftA (thr Nat) (pt (.var y.s) (.var .z))).star
      (liftA (thr Nat) (isNum (.var .z) v))).Entails
      ((cellF y v).assn.wk (A := .base SBase.val)) := by
  rw [cellF_assn, liftA_wk, pt_wk_num]
  intro γ p hp
  obtain ⟨a, b, ⟨ha, ea, oa⟩, ⟨hb, eb, ob⟩, hj⟩ := hp
  obtain ⟨hv, h0⟩ := mem_isNum.mp hb
  let _ : SepAlg (LPart Nat (Heap Nat) (thr Nat).Fml) :=
    (inferInstance : NomSepAlg Nat (LPart Nat (Heap Nat) (Fml Nat))).toSepAlg
  have zero : b = emp := Prod.ext (Prod.ext h0 eb) ob
  rw [zero] at hj
  obtain rfl := join_func hj (join_emp a)
  refine ⟨?_, ea, oa⟩
  rwa [mem_pt, val_numT, ← hv]

-- The saved read reply supplies the postcondition of the write. Frame the
-- source byte, the value equality and everything outside the two cells.
theorem byte_rule {x y : Var Γ (.base SBase.loc)} {u v : Nat} {F : CAssn (thr Nat) Γ}
    {L : LTyR (thr Nat).parts Γ (.arr .unit)} {μ : Mode} {ε : Fx}
    {k : CTm (thr Nat) (.unit :: .base SBase.val :: Γ) (.arr .unit) .reg}
    (h : CDerOn (specs Nat) (eff Nat) (ax Nat) CRule.NoEqEffect
      (.reg μ L.wk.wk k (((cellF x u).assn.star ((cellF y u).assn.star F)).wk.wk) ε)) :
    CDerOn (specs Nat) (eff Nat) (ax Nat) CRule.NoEqEffect
      (.reg μ L (.op SEOp.read (.var x) (.op SEOp.write (.pair (.var y.s) (.var .z)) k))
        ((cellF x u).assn.star ((cellF y v).assn.star F)) (Fx.both Fx.one (Fx.both Fx.detNb ε))) := by
  let G : CAssn (thr Nat) (.base SBase.val :: Γ) :=
    (liftA (thr Nat) (isNum (.var .z) u)).star (((cellF x u).assn.star F).wk)
  refine CDerOn.conseq (by decide) μ (CDerOn.op (by decide) μ (f := SEOp.read)
    (.var x) (numT u) (F := (cellF y v).assn.star F) ?_)
    (entails_of_eq (by rw [cellF_assn, read_preAt]))
  refine CDerOn.conseq (by decide) μ (CDerOn.op (by decide) μ (f := SEOp.write)
    (.pair (.var y.s) (.var .z)) .unit (F := G) ?_)
    (entails_frame (liftA _ (pt (.var y.s) (numT v))) G
      (liftA_mono (pt_entails_ptAny _ _)) ?_ (by rw [write_preAt]))
  · refine CDerOn.conseq (by decide) μ h ?_
    rw [write_postAt, ← liftA_wk, ← wk_star]
    unfold G
    rw [← star_assoc]
    intro γ p hp
    obtain ⟨a, b, ha, hb, hj⟩ := hp
    have hy := reply_entails y u _ ha
    rw [star_left_comm]
    exact ⟨a, b, hy, hb, hj⟩
  · unfold G
    rw [read_postAt_num, liftA_star, wk_star, wk_star, cellF_assn, cellF_assn, liftA_wk, liftA_wk,
      pt_wk_num, pt_wk_num]
    rw [star_left_comm, star_assoc]

end
end Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Copy.Proofs
