module

public import Silmaril.SSA.RecordSaturation.Single.Defs
public import Silmaril.Proofs.SSA.RecordSaturation.Heap
public import Silmaril.Proofs.SSA.RecordSaturation.Pure
import Silmaril.SSA.TypedCompleteness.Thms
import Silmaril.SSA.BasePreservation.Endpoints.Thms

/-! Lift the region retraction of typed C2 to arbitrary, possibly ghost, labels. -/

public section

namespace SSA.RecordSaturation.Proofs

open Ref SSA.Std HeapTypicality BaseRuleRepair TypedCompleteness
open Silmaril.SSA.AssertionCompleteness (realize)
open Silmaril.SSA.AssertionCompleteness.Pointers (unrestricted)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
  {A : sig.Ty} {L : LTyR (model N) Γ l} {M : LTyR (model N) Γ k}
  {t u : RTm (model N) Γ l (.lab k)}

local notation "D" => Der (specs N) (effects N)
local notation "X" => exits (model N) Γ l
local notation "Y" => exits (model N) Γ (LTy.arr (LTy.erase l))

theorem presuppose (d : D (.eqLab L t u M)) : TypedEquation (specs N) (effects N) L t u M :=
  let p := BasePreservation.Endpoints.label (fun _ _ _ _ h => h) d
  ⟨p.1, p.2, d⟩

private theorem tag : tagged (unrestricted (model N) Γ l) = Y := by
  apply congrArg (fun P => LTyR.arr (I := model N) l.erase P .one)
  apply Assn.ext
  rintro ⟨γ, x⟩
  ext w
  exact ⟨fun _ => trivial, fun _ => admitted γ x w⟩

private theorem realize_wk {p : sig.CTy} (v : LTm sig Γ l p) :
    (realize (model N) v).wk (A := A) = realize (model N) v.wk :=
  (rename v Ren.wk).symm

private theorem plug {p : sig.CTy} (v : LTm sig Γ l p) (s : Lbl sig Γ k l) :
    (realize (model N) v).ssubst (realize (model N) s) = realize (model N) (v.ssubst s) := by
  induction v <;> simp only [realize, RTm.ssubst, LTm.ssubst, realize_wk, *]

theorem single_wk : (single t).wk (A := A) = single t.wk := by
  unfold single RTm.wk
  rw [RTm.ren, ← rename, LTm.unpack_ren, LTm.ren]

private theorem pack : D (.lab .part X (realize (model N) (LTm.pack l .stoup)) Y) := by
  rw [← tag]
  exact typed_pack _

private theorem unpack : D (.lab .part Y (realize (model N) (LTm.unpack l .stoup)) X) := by
  rw [← tag]
  exact typed_unpack _

theorem single_eq (d : D (.eqLab X t u M)) : D (.eqLab Y (single t) (single u) M) :=
  unpack.reflLab.congSletLab d

private theorem round (d : D (.lab .part X t M)) :
    D (.eqLab X (.slet (realize (model N) (LTm.pack l .stoup)) (single t)) t M) := by
  have e := unpack_pack (Sg := specs N) X
  have a := Der.eqEffectLab (presuppose e).left (LTyR.set_set ..) e .stoup
  have b : D (.lab .part X (.slet (realize (model N) (LTm.pack l .stoup)) (single t)) M) :=
    Der.sletLab pack (Der.sletLab unpack d)
  have h : (single t).ssubst (realize (model N) (LTm.pack l .stoup)) =
      .slet (realize (model N) (LTm.unpack l (LTm.pack l .stoup))) t := by
    rw [single, RTm.ssubst, plug, LTm.unpack_ssubst, LTm.stoup_ssubst]
  have f := Der.stoupBetaLab b (h.symm ▸ Der.sletLab a d)
  rw [h] at f
  have i : D (.eqLab X (.slet .stoup t) (t.ssubst .stoup) M) :=
    .stoupBetaLab (.sletLab .stoup d) (by rwa [ssubst_id])
  rw [ssubst_id] at i
  exact f.transLab ((e.congSletLab d.reflLab).transLab i)

theorem single_iff (dt : D (.lab .part L t (M.set .none))) (du : D (.lab .part L u (M.set .none))) :
    D (.eqLab L t u M) ↔ D (.eqLab Y (single t) (single u) (close M)) := by
  rw [saturated_iff dt du]
  refine ⟨single_eq, fun d => ?_⟩
  have e := pack.reflLab.congSletLab (d.effEqLab rfl (LTyR.set_set (close M) .none .none).symm)
  exact ((round (close_typed dt)).symmLab.transLab (e.transLab (round (close_typed du)))).effEqLab
    rfl (LTyR.set_set ..)

end SSA.RecordSaturation.Proofs
