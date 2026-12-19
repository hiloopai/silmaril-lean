module

public import Silmaril.Proofs.SSA.WitnessElimination.TableSingle
import Silmaril.Proofs.SSA.WitnessElimination.Fibers
import Silmaril.SSA.RecordObstruction.Thms

/-! Lift the sort induction of RecordSaturation to typed clients with
region equations. Independent extension of Neel Krishnaswami's
*ssa-v2*, §4.11. See `NOTICES/KrishnaswamiSSA`. -/

public noncomputable section
namespace SSA.WitnessElimination.Table.Proofs
open Ref SSA.Std RecordSaturation BaseRuleRepair HandlerChains HeapTypicality Nom BaseStructure
variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A Y : sig.Ty} {l : sig.LTy}
    {L : LTyR (model N) Γ l} {t u : RTm (model N) Γ l (.lab (.arr A))}
    {P : Assn (model N) (A :: Y :: Γ)} {T : Specs (model N)}
local notation "TE" => TypedEquation (extended T) (effects N)

theorem of_no_test {k : sig.LTy} {r s : RTm (model N) Γ l (.lab k)} {B : LTyR (model N) (Y :: Γ) k}
    (ok : ¬ Test T Γ Y) (d : TE L.wk r.wk s.wk B) : TE L r s B.ex := by
  have a := Der.exLab d.left
  have b := Der.exLab d.right
  rw [WitnessElimination.Proofs.forget_ex] at a b
  refine ⟨a, b, ?_⟩
  by_contra no
  exact ok (failure_iff.mp ⟨l, k, L, r, s, B, d, a, b, no⟩)

private theorem reindex (σ : Subst Γ Δ) (v : Tm sig .pure Δ Y)
    (hs : ∀ δ, supp (𝔸 := N) ((model N).substEnv (σ.cons v) δ) = supp δ)
    (d : TE L.wk t.wk u.wk (.arr A P .none)) :
    TE (L.substS σ) (t.subst σ) (u.subst σ) ((LTyR.arr A P .none).substS (σ.cons v)) := by
  have a := der_subst (heapSubst N) d.left (σ.cons v) hs
  have b := der_subst (heapSubst N) d.right (σ.cons v) hs
  have e := der_subst (heapSubst N) d.equation (σ.cons v) hs
  have g : TE (L.wk.substS (σ.cons v)) (t.wk.subst (σ.cons v)) (u.wk.subst (σ.cons v))
      ((LTyR.arr A P .none).substS (σ.cons v)) := ⟨a, b, e⟩
  simpa only [LTyR.substS_wk_cons, WitnessElimination.Proofs.drop] using g

private abbrev wk (Y : sig.Ty) (Γ : Ctx sig) := Subst.ofRen (Ren.wk (A := Y) (Γ := Γ))

private theorem choose {Z : sig.Ty} (v : Tm sig .pure (Z :: Γ) Y)
    (hs : ∀ γ z, supp (𝔸 := N) ((model N).val v (γ, z)) = supp z)
    (ok : ¬ Test T Γ Z) (d : TE L.wk t.wk u.wk (.arr A P .none)) :
    TE L t u (((LTyR.arr A P .none).substS ((wk Z Γ).cons v)).ex) := by
  have p := reindex (wk Z Γ) v (by
    rintro ⟨γ, z⟩
    rw [Model.substEnv_cons, wk, Model.substEnv_ofRen, Model.renEnv_wk, supp_prod, supp_prod, hs]) d
  simp only [wk, ← wk_eq_subst, LTyR.substS_ofRen, ← LTyR.wk_eq_ren] at p
  exact of_no_test ok p

private theorem sum_ok {Z : sig.Ty} (bit : ¬ Test T Γ RecordObstruction.Bit)
    (a : ¬ Test T Γ Y) (b : ¬ Test T Γ Z) : ¬ Test T Γ (.sum Y Z) := by
  rintro ⟨C, A, t, u, P, _, _, d, bad⟩
  let L := LTyR.arr (I := model N) (Γ := Γ) C .top .one
  have p := choose (.inl (.var .z)) (fun γ z => by rw [Model.val, Model.val_var, Res.supp_inl]; rfl) a d
  have q := choose (.inr (.var .z)) (fun γ z => by rw [Model.val, Model.val_var, Res.supp_inr]; rfl) b d
  have merge {M U : LTyR (model N) Γ (.arr A)} (p : TE L t u M) (q : TE L t u U) :
      Der (extended T) (effects N) (.eqLab L t u (M.meet U)) := by
    by_contra no
    have f : RecordObstruction.Separation (extended T) (effects N) L t u (M.meet U) :=
      ⟨(BaseRecordEquality.set_none_meet M U) ▸ p.left.meet q.left,
        (BaseRecordEquality.set_none_meet M U) ▸ p.right.meet q.right, no⟩
    obtain ⟨g, h⟩ := RecordObstruction.tag_failure (heapSubst N) p q f
    exact bit (failure_iff.mp ⟨_, _, L, t, u, _, g, h⟩)
  apply bad [] ∘ (core_iff d []).mp
  refine (merge p q).subEq (.arr ?_ (Fx.le_none _))
  rintro ⟨γ, x⟩ w ⟨(y | z), h⟩
  · left
    refine ⟨y, ?_⟩
    change w ∈ P.sat ((model N).substEnv ((wk Y Γ).cons (.inl (.var .z))) (γ, y), x)
    rwa [Model.substEnv_cons, wk, Model.substEnv_ofRen, Model.renEnv_wk, Model.val, Model.val_var]
  · right
    refine ⟨z, ?_⟩
    change w ∈ P.sat ((model N).substEnv ((wk Z Γ).cons (.inr (.var .z))) (γ, z), x)
    rwa [Model.substEnv_cons, wk, Model.substEnv_ofRen, Model.renEnv_wk, Model.val, Model.val_var]

private theorem pair_ok {Z : sig.Ty} (a : ¬ Test T Γ Y) (b : ¬ Test T (Y :: Γ) Z) :
    ¬ Test T Γ (.prod Y Z) := by
  rintro ⟨C, A, t, u, P, _, _, d, bad⟩
  let σ := (wk Y Γ).comp (wk Z (Y :: Γ))
  let v : Tm sig .pure (Z :: Y :: Γ) (.prod Y Z) := .pair (.var (.s .z)) (.var .z)
  have env (γ : (model N).env Γ) (y : (model N).ty Y) (z : (model N).ty Z) :
      (model N).substEnv (σ.cons v) ((γ, y), z) = (γ, (y, z)) := by
    dsimp only [σ]
    rw [Model.substEnv_cons, Model.substEnv_comp, wk, wk,
      Model.substEnv_ofRen, Model.substEnv_ofRen, Model.renEnv_wk, Model.renEnv_wk]
    simp only [v, Model.val, Model.val_var]
    rfl
  have p := reindex σ v (by
    rintro ⟨⟨γ, y⟩, z⟩
    rw [env]
    simp only [supp_prod, Finset.union_assoc]) d
  simp only [σ, ← subst_type_comp, ← subst_subst, wk, ← wk_eq_subst, LTyR.substS_ofRen,
    ← LTyR.wk_eq_ren] at p
  have h := of_no_test a (of_no_test b p)
  apply bad [] ∘ (core_iff d []).mp
  refine h.equation.subEq (.arr ?_ (Fx.le_refl _))
  rintro ⟨γ, x⟩ w ⟨⟨y, z⟩, q⟩
  refine ⟨y, z, ?_⟩
  change w ∈ P.sat ((model N).substEnv (σ.cons v) ((γ, y), z), x)
  rwa [env]

theorem all_failure_iff (T : Specs (model N)) :
    (∃ Γ Y, Failure T Γ Y) ↔ (∃ Γ, Test T Γ RecordObstruction.Bit) ∨ (∃ Γ b, Test T Γ (.base b)) := by
  constructor
  · rintro ⟨Γ, Y, f⟩
    by_contra no
    suffices ∀ Y Γ, ¬ Test T Γ Y from this Y Γ (failure_iff.mp f)
    intro Y
    induction Y with
    | base b => exact fun Γ h => no (.inr ⟨Γ, b, h⟩)
    | prod Y _ a b => exact fun Γ => pair_ok (a Γ) (b (Y :: Γ))
    | sum _ _ a b => exact fun Γ => sum_ok (fun h => no (.inl ⟨Γ, h⟩)) (a Γ) (b Γ)
    | zero =>
      rintro Γ ⟨C, A, t, u, P, _, _, d, bad⟩
      apply bad [] ∘ (core_iff d []).mp
      exact (WitnessElimination.ex (heapSubst N) d ⟨[], fun _ _ h => h.1.choose.elim⟩).equation
    | unit =>
      rintro Γ ⟨C, A, t, u, P, _, _, d, bad⟩
      apply bad [] ∘ (core_iff d []).mp
      refine (WitnessElimination.Proofs.instance_eq (heapSubst N) .unit d.equation).subEq (.arr ?_ (Fx.le_refl _))
      rintro ⟨γ, x⟩ w ⟨⟨⟩, h⟩
      rw [fiber_at]
      exact h
  · rintro (⟨Γ, h⟩ | ⟨Γ, b, h⟩)
    · exact ⟨Γ, _, failure_iff.mpr h⟩
    · exact ⟨Γ, .base b, failure_iff.mpr h⟩

end SSA.WitnessElimination.Table.Proofs
