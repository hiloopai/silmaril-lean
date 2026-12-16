module

public import Silmaril.Proofs.SSA.RecordSaturation.Domains
public import Silmaril.SSA.BaseRecordEquality.Meet.Thms

public section

namespace SSA.RecordSaturation.Proofs

open Ref

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W] {S : Sig}
    {I : Model N S W} {Γ : Ctx S} {l k : S.LTy} {Sg : Specs I} {E : EffAlg I}
    {L K : LTyR I Γ l} {M : LTyR I Γ k} {t u : RTm I Γ l (.lab k)}

open BaseRuleRepair

variable {Y : LTyR I Γ k} {A : S.Ty} {B : LTyR I (A :: Γ) k}

theorem close_typed (dt : Der Sg E (.lab .part L t (M.set .none))) :
    Der Sg E (.lab .part (exits I Γ l) t ((close M).set .none)) := by
  rw [close, LTyR.set_star]
  exact (dt.frameLab .top).narrowLab (exits_sub _)

theorem close_equation (d : TypedEquation Sg E L t u M) :
    TypedEquation Sg E (exits I Γ l) t u (close M) :=
  ⟨close_typed d.left, close_typed d.right, (saturated_iff d.left d.right).mp d.equation⟩

theorem meet_typed (a : Der Sg E (.lab .part L t (M.set .none)))
    (b : Der Sg E (.lab .part L t (Y.set .none))) :
    Der Sg E (.lab .part L t ((M.meet Y).set .none)) :=
  BaseRecordEquality.set_none_meet M Y ▸ a.meet b

theorem ex_typed (a : Der Sg E (.lab .part L.wk t.wk (B.set .none))) :
    Der Sg E (.lab .part L t (B.ex.set .none)) :=
  ex_set B ▸ a.exLab

theorem meet_iff (d : TypedEquation Sg E L t u M) (e : TypedEquation Sg E L t u Y) :
    TypedEquation Sg E L t u (M.meet Y) ↔
      TypedEquation Sg E (exits I Γ l) t u ((close M).meet (close Y)) := by
  have ht := meet_typed d.left e.left
  have hu := meet_typed d.right e.right
  have eq := (saturated_iff ht hu).trans (on_same (close_meet M Y))
  exact ⟨fun h => ⟨meet_typed (close_typed d.left) (close_typed e.left),
    meet_typed (close_typed d.right) (close_typed e.right), eq.mp h.equation⟩,
    fun h => ⟨ht, hu, eq.mpr h.equation⟩⟩

theorem close_witness (d : TypedEquation Sg E L.wk t.wk u.wk B) :
    TypedEquation Sg E (exits I Γ l).wk t.wk u.wk (close B) := by
  rw [exits_wk]
  exact close_equation d

theorem ex_iff (d : TypedEquation Sg E L.wk t.wk u.wk B) :
    TypedEquation Sg E L t u B.ex ↔ TypedEquation Sg E (exits I Γ l) t u (close B).ex := by
  have ht := ex_typed d.left
  have hu := ex_typed d.right
  have eq := (saturated_iff ht hu).trans (on_same (close_ex B))
  have h := close_witness d
  exact ⟨fun a => ⟨ex_typed h.left, ex_typed h.right, eq.mp a.equation⟩,
    fun a => ⟨ht, hu, eq.mpr a.equation⟩⟩

end SSA.RecordSaturation.Proofs
