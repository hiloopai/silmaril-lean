module

public import Silmaril.SSA.LabelCuts.Observation.Defs
import Silmaril.Proofs.SSA.LabelCuts.Image
import Silmaril.SSA.BasePreservation.RootBeta.Thms
import Silmaril.SSA.BasePreservation.Endpoints.Thms
import Silmaril.SSA.RuleCorrespondence.Control

public noncomputable section
namespace SSA.LabelCuts.Observation.Proofs
open Ref SSA.Std BasePreservation BaseStructure Escape SepAlg Nom
open Coarse (Data)
open Weakening (load ptr)

variable {N : Type} [DecidableEq N] [Infinite N]

private abbrev broad (N : Type) [DecidableEq N] [Infinite N] : LTyR (model N) [Addr] (.arr Data) :=
  .arr Data .emp .one

private theorem points : (cell N).Entails (Coarse.points N .z) := by
  intro γ w hw
  refine (Coarse.points_at _ _ _).mpr ⟨γ.2, ?_⟩
  simpa only [cell, pt, Set.mem_ofPred_eq, Weakening.val_ptr, Model.val, Model.var] using hw

private theorem unit_load :
    (load (𝔸 := N) (.s .z : Var [.unit, Addr] Addr)).subst₁ .unit = load .z := by
  simp only [load, RTm.subst₁, RTm.subst, Tm.subst, Subst.cons, Subst.id, Subst.lift, Tm.up_pure, Tm.wk, Tm.ren]
  rfl

private theorem senders : Proven (.eqLab (broad N) (observed N) (direct N) (entry N)) := by
  have d := (Coarse.inspect_iff (X := Assn.emp) .z (points (N := N))).mpr (fun _ _ _ => rfl)
  have e : Proven (.eqReg (broad N) (Coarse.inspect N .z) (load .z) (cell N)) :=
    (unit_load (N := N)) ▸ (Coarse.contract_unit d).2
  exact .congLam (weaken_nameFree (heapSubst N) e .unit (fun x => supp_punit x))

private theorem direct_type : Proven (.lab .part (exit N) (direct N) (entry N)) := by
  have d : Proven (.reg .tot (exit N) (load .z) (cell N) Fx.detNb) := (unit_load (N := N)) ▸ (Coarse.reverse N).2.2.1
  have w := weaken_nameFree (heapSubst N) d .unit (fun x => supp_punit x)
  exact .lam (𝓔 := HeapTypicality.effects N) (ε := Fx.none) (.subEffectReg (.forgetReg w) (Fx.le_none _))

private theorem jump {P : Assn (model N) [Data, Addr]} (v : Tm sig .pure [Data, Addr] Data)
    (h : ∀ a z w, w ∈ P.sat (((), a), z) → (model N).val v (((), a), z) = Val.name a ∧ w = emp) :
    Proven (.reg .part (exit N).wk (.app .stoup v) P Fx.one) := by
  refine .conseq (.app .stoup v (Fx.le_refl _)) ?_
  rintro ⟨⟨⟨⟩, a⟩, z⟩ w hw
  exact (Weakening.result_iff _ _ _).mpr (h a z w hw)

private theorem fixed_type : Proven (.lab .part (exit N) (constant N) (broad N)) := by
  refine .lam (𝓔 := HeapTypicality.effects N) (ε := Fx.one) (jump _ ?_)
  intro a z w hw
  exact ⟨Weakening.val_ptr .., hw⟩

private theorem handlers : Proven (.eqLab (exit N) (constant N) .stoup (exit N)) := by
  let V : Tm sig .pure [Data, Addr] Data := ptr (.s .z)
  let Z : Tm sig .pure [Data, Addr] Data := .var .z
  have b := jump (N := N) (P := Weakening.result N) Z (by
    intro a z w hw
    simpa [Z, Model.val, Model.var] using (Weakening.result_iff a z w).mp hw)
  have a := jump (P := Weakening.result N) V (fun a z w hw =>
    ⟨Weakening.val_ptr .., ((Weakening.result_iff a z w).mp hw).2⟩)
  have e : Proven (.eqReg (exit N).wk (.app .stoup V) (.app .stoup Z) (Weakening.result N)) := by
    have same : ∀ γ, ((Weakening.result N).sat γ).Nonempty → (model N).val V γ = (model N).val Z γ := by
      rintro ⟨⟨⟨⟩, x⟩, z⟩ ⟨w, hw⟩
      simpa [V, Z, Weakening.val_ptr, Model.val_var, Model.var] using ((Weakening.result_iff x z w).mp hw).1.symm
    let ret : RTm (model N) [Data, Data, Addr] (.arr Data) .reg := .app .stoup (.var .z)
    have h (v : Tm sig .pure [Data, Addr] Data) : ret.subst₁ v = .app .stoup v := by
      simp [ret, RTm.subst₁, RTm.subst, Tm.subst, Subst.cons]
    rw [← h V] at a ⊢
    rw [← h Z] at b ⊢
    exact Der.rewrite ret same a b
  exact (Der.congLam e).transLab (.arrEta (.lam (𝓔 := HeapTypicality.effects N) (ε := Fx.one) b) .stoup)

theorem chain : Chain .bind Proven (exit N) (entry N) (constant N) (observed N) .stoup (direct N) :=
  .trans (.link (.reflLab fixed_type) senders) (.link handlers (.reflLab direct_type))

theorem incompatible (K : LTyR (model N) [Addr] (.arr Data))
    (dt : Proven (.lab .part K (observed N) (entry N))) :
    ¬ AgreeLab (constant N) .stoup K := by
  intro a
  have d := RootBeta.apply_lam dt .unit
  have drop : ((Coarse.inspect N (.z : Var [Addr] Addr)).wk (A := .unit)).subst₁ .unit = Coarse.inspect N .z := by
    rw [RTm.subst₁, wk_eq_subst, subst_subst]
    rw [show (Subst.ofRen (Ren.wk (Γ := [Addr]) (A := .unit))).comp ((Subst.id [Addr]).cons .unit) =
      Subst.id [Addr] by funext A x; simp [Subst.comp, Subst.ofRen, Ren.wk, Subst.cons, Tm.subst]]
    exact RuleCorrespondence.subst_identity _
  rw [drop] at d
  obtain ⟨x⟩ := Infinite.nonempty N
  obtain ⟨y, hy⟩ := exists_ne x
  let γ : (model N).env [Addr] := ((), x)
  have hw : Heap.single x (.name x) ∈ (cell N).sat γ := by
    simp only [cell, pt, Set.mem_ofPred_eq, Weakening.val_ptr, Model.val, Model.var, γ]
  have bad := Coarse.inspect_exit d hw (points γ hw) y
  have h := a γ (.name y) emp bad emp emp (join_emp emp)
  simp only [constant, RTm.den, Weakening.val_ptr, Model.var, γ, Machine.out_ret] at h
  have he := Option.some.inj (Set.singleton_injective (Option.some.inj h))
  exact hy (Val.name.inj (Prod.mk.inj (Res.eq_of_mk_eq_mk_empty he).1).1.symm)

theorem no_interface (K L : LTyR (model N) [Addr] (.arr Data))
    (a : Proven (.eqLab L (constant N) .stoup K))
    (b : Proven (.eqLab K (observed N) (direct N) (entry N))) : False :=
  incompatible K (Endpoints.label (fun _ _ _ _ h => h) b).1 (LabelCuts.Proofs.sound a).2.2

end SSA.LabelCuts.Observation.Proofs
