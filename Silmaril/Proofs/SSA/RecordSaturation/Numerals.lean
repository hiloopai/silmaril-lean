module

public import Silmaril.Proofs.SSA.RecordSaturation.Single
import Silmaril.SSA.BasePreservation.AddressTest.Thms
import Silmaril.SSA.RecordObstruction.Thms
import Silmaril.SSA.Krishnaswami.Std.Fml.Defs

/-! For a numeric tag the added value sort has empty support *on the
selected inputs*. Its other values may carry names. -/

public section

namespace SSA.RecordSaturation.Proofs

open Ref Nom SSA.Std BaseStructure HeapTypicality BaseRuleRepair RecordObstruction

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
  {Y : sig.Ty} {L : LTyR (model N) Γ l} {M U : LTyR (model N) Γ k}
  {B : LTyR (model N) (Y :: Γ) k} {t u : RTm (model N) Γ l (.lab k)}

local notation "D" => Der (specs N) (effects N)

theorem hide (h : ¬ ExFailure N Γ Y) (d : D (.eqLab L.wk t.wk u.wk B)) :
    D (.eqLab L t u B.ex) := by
  by_contra hn
  have p := presuppose d
  exact h ⟨l, k, L, t, u, B, p, ex_typed p.left, ex_typed p.right, hn⟩

private abbrev data : sig.Ty := .base .val
private noncomputable abbrev mark (M : LTyR (model N) Γ k) (n : ℕ) :=
  (M.wk.and (Assn.eqTop (numT n))).set .none

private theorem marked (d : D (.eqLab L t u M)) (n : ℕ) :
    D (.eqLab L.wk t.wk u.wk (mark M n)) := by
  let σ := Subst.ofRen (Ren.wk (Γ := Γ) (A := data))
  have hp : SubD (M.substS σ) (mark M n) := by
    apply restrict
    intro δ x
    rw [LTyR.at_and, show σ = Subst.ofRen Ren.wk from rfl, LTyR.substS_ofRen, ← LTyR.wk_eq_ren]
    exact Set.inter_subset_left
  have e := BasePreservation.AddressTest.point_eqLab d hp (by
    rintro ⟨γ, v⟩ x ⟨w, hw⟩
    rw [mark, LTyR.at_set, LTyR.at_and] at hw
    have ev : v = Val.num n := hw.2.trans (val_numT n γ)
    rw [show σ = Subst.ofRen Ren.wk from rfl, Model.substEnv_ofRen, Model.renEnv_wk,
      supp_prod, ev, Val.supp_num, Finset.union_empty])
  simpa only [σ, ← wk_eq_subst, LTyR.substS_ofRen, ← LTyR.wk_eq_ren] using e

theorem numeric_meet (h : ¬ ExFailure N Γ (.base .val))
    (d : D (.eqLab L t u M)) (e : D (.eqLab L t u U)) : D (.eqLab L t u (M.meet U)) := by
  have a := presuppose (marked d 0)
  have b := presuppose (marked e 1)
  have eq := no_crossing (heapSubst N) a b (by
    intro δ x
    simp only [mark, LTyR.at_set, LTyR.at_and]
    rintro ⟨_, ⟨⟨_, ha⟩, _⟩, _, ⟨⟨_, hb⟩, _⟩, _⟩
    have f : (Val.num 0 : Val N) = Val.num 1 :=
      (val_numT 0 δ.1).symm.trans ((ha.symm.trans hb).trans (val_numT 1 δ.1))
    cases f)
  refine on_subset ?_ (hide h eq)
  intro γ x
  simp only [mark, LTyR.at_ex, LTyR.at_meet, LTyR.at_set, LTyR.at_and, LTyR.at_wk]
  rintro w (p | q)
  · exact ⟨(model N).val (numT 0) γ, .inl ⟨p, rfl⟩⟩
  · exact ⟨(model N).val (numT 1) γ, .inr ⟨q, rfl⟩⟩

end SSA.RecordSaturation.Proofs
