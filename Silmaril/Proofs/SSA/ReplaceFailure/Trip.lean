module

public import Silmaril.Proofs.SSA.ReplaceFailure.Issue

/-! Replacement at the permissive exit compares two ways of producing
the pointer. The direct implementation cancels by fresh availability. -/

@[expose] public noncomputable section
namespace SSA.ReplaceFailure.Proofs
open Ref Nom SepAlg BaseStructure
variable {Γ Δ : Ctx S}

theorem arm_ren (ρ : Ren Γ Δ) : arm.ren ρ.lift = arm := by
  simp only [arm, probe, done, RTm.exit, RTm.ren, Tm.ren]
  congr 3 <;> apply Assn.ext
  · rintro ⟨⟨γ, v⟩, u⟩
    simp only [Assn.ren, Assn.map]
    rw [Model.renEnv_lift, Model.renEnv_lift]
    simp only [Assn.wk, Assn.map, cell, Model.val, Model.var]
  · rintro ⟨⟨⟨⟨γ, v⟩, u⟩, i⟩, j⟩
    simp only [Assn.ren, Assn.map]
    rw [Model.renEnv_lift, Model.renEnv_lift, Model.renEnv_lift, Model.renEnv_lift]
    simp only [Assn.wk, Assn.map, cell, Model.val, Model.var]

theorem arm_subst (v : Tm S .pure Γ V) : arm.subst₁ v = probe (cell v) := by
  simp only [arm, probe, done, RTm.exit, RTm.subst₁, RTm.subst, Tm.subst]
  congr 3 <;> apply Assn.ext
  · rintro ⟨γ, u⟩
    simp only [Assn.substS, Assn.map]
    rw [Model.substEnv_lift, Model.substEnv_cons]
    simp only [Assn.wk, Assn.map, cell, Model.val, Model.var]
  · rintro ⟨⟨⟨γ, u⟩, i⟩, j⟩
    simp only [Assn.substS, Assn.map]
    rw [Model.substEnv_lift, Model.substEnv_lift, Model.substEnv_lift, Model.substEnv_cons]
    simp only [Assn.wk, Assn.map, cell, Model.val, Model.var]

private theorem direct_type : Der sg E (.reg .tot (.arr V post .one) (Weakening.direct ℕ) .emp Fx.detNb) := by
  refine .subEffectReg (𝓔 := E) (ε := Fx.detNb.both Fx.one) (.new (𝓔 := E) (ε := Fx.one)
    (.conseq (.app .stoup (Weakening.ptr .z) (Fx.one_le _)) ?_))
    ⟨False.elim, fun _ => ⟨trivial, trivial⟩, fun _ => ⟨trivial, trivial⟩⟩
  rintro ⟨⟨⟩, a⟩ w ⟨rfl, hf⟩
  change emp ∈ post.sat (.unit, I.val (Γ := [N]) (Weakening.ptr .z) (.unit, a))
  rw [Weakening.val_ptr]
  simp only [Model.var]
  exact (Standard.freshExit_iff ..).mpr ⟨a, by rw [Weakening.empty_support]; simp,
    (Weakening.result_iff ..).mpr ⟨rfl, rfl⟩⟩

private theorem arm_type : Der sg E (.reg .part (allU (Γ := [])).wk arm (post.star Assn.emp) Fx.none) := by
  refine .conseq (probe_type (exact_cell _)) ?_
  rintro ⟨γ, v⟩ w ⟨p, _, ⟨a, ⟨_, hp⟩, _⟩, rfl, j⟩
  change p = emp at hp
  exact (join_func j (join_emp p)).trans hp

private theorem right_type : Der sg E (.reg .part allU (ReplaceEndpoints.statement .emp result arm)
    (Assn.emp.star Assn.emp) Fx.none) := by
  unfold ReplaceEndpoints.statement
  rw [arm_ren, arm_ren]
  refine .subEffectReg (𝓔 := E) (ε := Fx.detNb.both (Fx.detNb.both (Fx.none.both Fx.none))) ?_ (Fx.le_none _)
  refine .exhale (𝓔 := E) (ε := Fx.detNb.both (Fx.none.both Fx.none)) .unit
    (determine (P := .emp) fun _ _ h _ k => h.trans k.symm) ?_
  refine .new (𝓔 := E) (ε := Fx.none.both Fx.none)
    (.inhale (𝓔 := E) (ε := Fx.none) (.conseq (probe_type (exact_cell _)) ?_))
  rintro _ w ⟨_, _, ⟨_, rfl⟩, ⟨⟨rfl, _⟩, _⟩, j⟩
  exact join_func j (join_emp _)

private theorem replace {c : Reg [] V} (h : Der sg E (.reg .tot (.arr V post .one) c .emp Fx.detNb)) :
    Der sg E (.eqReg allU (.slet (.lam arm) c) (ReplaceEndpoints.statement .emp result arm) .emp) := by
  have nc : NoChoice result :=
    ⟨fun _ _ _ _ _ h k => h.2.trans k.2.symm, fun _ _ _ _ _ _ _ _ _ _ h k => h.1.trans k.1.symm⟩
  have e := ReplaceEndpoints.from_statement (F := .emp) h trivial (fun _ _ p _ q => p.trans q.symm)
    nc (fun y => ⟨y, rfl⟩) arm_type right_type
  exact .conseqEq e (fun _ w hw => ⟨w, emp, hw, rfl, join_emp w⟩)

private theorem before {c : Reg [] V} (h : Der sg E (.reg .tot (.arr V post .one) c .emp Fx.detNb)) :
    Der sg E (.reg .part allU (.slet (.lam arm) c) .emp Fx.none) :=
  .subEffectReg (.conseq (ReplaceEndpoints.implementation (F := .emp) h arm_type)
    (fun _ w hw => ⟨w, emp, hw, rfl, join_emp w⟩)) (Fx.le_none _)

private theorem direct_eq : Der sg E (.eqReg allU (.slet (.lam arm) (Weakening.direct ℕ)) done .emp) := by
  let a := Weakening.ptr (Γ := [N]) .z
  let X := (Assn.emp : Assn I [N]).and .fresh
  have typed : Der sg E (.reg .part allU (.app (.lam arm) a) X Fx.none) :=
    .conseq (.app (P := .emp) (.lam (L := allU) (𝓔 := E) (ε := Fx.none) (probe_type (exact_cell _))) a (Fx.le_none _))
      (fun _ _ h => h.1)
  have other : Der sg E (.reg .part allU (arm.subst₁ a) X Fx.none) := by
    rw [arm_subst]
    exact .conseq (probe_type (exact_cell a)) (fun _ _ h => h.1)
  have e := Der.arrBeta typed other
  rw [arm_subst] at e
  have he := Der.congNew (Γ := []) (𝓔 := E) (Sg := sg) (P := .emp) (L := allU) e
  have yy := Der.new (Γ := []) (Sg := sg) (P := .emp) (L := allU) (𝓔 := E) (ε := Fx.none) typed
  have es : (Weakening.direct ℕ).ssubst (.lam arm) = .new (.app (.lam arm) a) := by
    simp only [Weakening.direct, RTm.ssubst, RTm.wk, RTm.ren, arm_ren, a]
  rw [← es] at yy he
  exact (Der.stoupBetaReg (before direct_type) yy).transReg (he.transReg fresh_cancel)

theorem trip_eq : Der sg E (.eqReg (allU (Γ := [])) trip done .emp) :=
  (replace issue_type).transReg ((replace direct_type).symmReg.transReg direct_eq)

theorem trip_type : Der sg E (.reg .part (zeroU (Γ := [])) trip .emp Fx.one) := by
  have ro := (before issue_type).eqEffectReg trip_eq (stop _)
  have t := ro.roInv trivial .emp .emp Fx.one
  refine .subEffectReg (.narrowReg (.conseq t (fun _ w hw => ⟨w, emp, ⟨hw, hw⟩, rfl, join_emp w⟩))
    (.arr ?_ (Fx.one_le _))) ⟨fun _ => ⟨trivial, trivial⟩, fun _ => ⟨trivial, trivial⟩, fun _ => ⟨trivial, trivial⟩⟩
  rintro _ w ⟨_, _, ⟨_, rfl⟩, rfl, j⟩
  exact join_func j (join_emp _)

end SSA.ReplaceFailure.Proofs
