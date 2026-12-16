module

public import Silmaril.SSA.RecordSaturation.Names.Defs
public import Silmaril.Proofs.SSA.RecordSaturation.Dispatch
import Silmaril.SSA.BasePreservation.AddressTest.Thms
import Silmaril.SSA.BasePreservation.Endpoints.Thms

public section

namespace SSA.RecordSaturation.Proofs

open Ref Nom SSA.Std BaseStructure HeapTypicality BaseRuleRepair BaseRecordEquality

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy}
  {A Y : sig.Ty} {L : LTyR (model N) Γ l} {P : Assn (model N) (A :: Y :: Γ)}
  {φ : Fx} {t u : RTm (model N) Γ l (.lab (.arr A))}

local notation "D" => Der (specs N) (effects N)

private theorem jump (d : D (.eqLab L.wk t.wk u.wk (.arr A P φ))) :
    D (.eqReg L.wk (.app t.wk (.var .z)) (.app u.wk (.var .z)) (hidden (visible P))) := by
  let R := (visible P).map (fun (δ : (model N).env (Y :: A :: Γ)) =>
    ((δ.1.1, δ.2), δ.1.2)) fun _ _ => rfl
  let σ := Subst.ofRen (Ren.wk (Γ := Γ) (A := A))
  let T := (P.substS σ.lift.lift).and R.wk
  have sub : SubD ((LTyR.arr (I := model N) A P φ).substS σ.lift) (.arr A T .none) := by
    rw [LTyR.substS_arr]
    exact .arr (fun _ _ h => h.1) (Fx.le_none φ)
  have eq := BasePreservation.AddressTest.point_eqLab d sub (by
    rintro ⟨⟨γ, a⟩, y⟩ x ⟨w, hw⟩
    have v : supp (𝔸 := N) a ⊆ supp (γ, y) := hw.2.2
    rw [Model.substEnv_lift, show σ = Subst.ofRen Ren.wk from rfl, Model.substEnv_ofRen, Model.renEnv_wk]
    rw [supp_prod] at v
    simp only [supp_prod]
    exact Finset.union_subset (Finset.union_subset Finset.subset_union_left v) Finset.subset_union_right)
  simp only [LTyR.substS_wk, subst_wk, σ, ← wk_eq_subst, LTyR.substS_ofRen, ← LTyR.wk_eq_ren] at eq
  have ent : R.Entails (T.subst (.var (.s .z))) := by
    rintro ⟨⟨γ, x⟩, y⟩ w hw
    refine ⟨?_, hw⟩
    change w ∈ P.sat ((model N).substEnv σ.lift.lift (((γ, x), y), (model N).val (.var (.s .z)) ((γ, x), y)))
    rw [Model.val_var, Model.substEnv_lift, Model.substEnv_lift, show σ = Subst.ofRen Ren.wk from rfl,
      Model.substEnv_ofRen, Model.renEnv_wk]
    exact hw.1
  exact .exEq ((Der.congApp (v := .var (.s .z)) eq (fun _ => rfl)).conseqEq ent)

theorem on_visible (d : D (.eqLab L.wk t.wk u.wk (.arr A P φ))) :
    D (.eqLab L t u (.arr A (hidden (visible P)) .none)) := by
  have p := presuppose (on_subset (M := .arr A P φ) (Y := .arr A (visible P) .none) (fun _ _ _ h => h.1) d)
  have e := jump d
  obtain ⟨a, b⟩ := BasePreservation.Endpoints.region (fun _ _ _ _ h => h) e
  exact arrow_ext (ex_typed p.left) (ex_typed p.right) a b e

theorem residual_iff (d : D (.eqLab L.wk t.wk u.wk (.arr A P φ))) :
    D (.eqLab L t u (.arr A (hidden P) φ)) ↔ D (.eqLab L t u (.arr A (residual P) .none)) := by
  refine ⟨on_subset (fun _ _ _ h => h.1), fun bad => ?_⟩
  let T := (hidden P).and ((hidden (visible P)).star .top)
  let K := LTyR.arr (I := model N) A T Fx.none
  have p := presuppose d
  have sub : SubD ((LTyR.arr (I := model N) A P φ).ex.set .none) (K.set .none) :=
    restrict (fun _ _ _ h => h.1)
  have good : D (.eqLab L t u K) := change_exits ((ex_typed p.left).subLab sub)
    ((ex_typed p.right).subLab sub) (on_subset (M := close (.arr A (hidden (visible P)) .none))
      (fun _ _ _ h => h.2) ((on_visible d).frameEqLab .top))
  have cover : ObservableCover T (residual P) := cover_of_comparable (by
    intro δ
    by_cases h : (hidden P).sat δ ⊆ ((hidden (visible P)).star .top).sat δ
    · exact .inl (fun _ w => (w.2 h).elim)
    · exact .inr (fun _ w => ⟨w.1, h⟩))
  have e := meet_covered (M := K) (N := .arr A (residual P) .none) cover (presuppose good) (presuppose bad)
  refine on_subset ?_ e.equation
  intro γ x w hw
  by_cases h : (hidden P).sat (γ, x) ⊆ ((hidden (visible P)).star .top).sat (γ, x)
  · exact .inl ⟨hw, h hw⟩
  · exact .inr ⟨hw, h⟩

end SSA.RecordSaturation.Proofs
