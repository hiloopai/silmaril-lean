module

public import Silmaril.SSA.Krishnaswami.EEC.Dual.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/EEC/Dual.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

namespace EEC

section TypeClauses

variable {B : Type}

mutual
@[local simp]
theorem VTy.proof_dv_dv : (A : VTy B) → A.dv.dv = A
  | .base _ => rfl
  | .unit => rfl
  | .prod A A' => by
    show VTy.prod A.dv.dv A'.dv.dv = .prod A A'
    rw [VTy.proof_dv_dv A, VTy.proof_dv_dv A']
  | .zero => rfl
  | .sum A A' => by
    show VTy.sum A.dv.dv A'.dv.dv = .sum A A'
    rw [VTy.proof_dv_dv A, VTy.proof_dv_dv A']
  | .lolli P Q => by
    show VTy.lolli P.dc.dc Q.dc.dc = .lolli P Q
    rw [CTy.proof_dc_dc P, CTy.proof_dc_dc Q]
@[local simp]
theorem CTy.proof_dc_dc : (P : CTy B) → P.dc.dc = P
  | .ans => rfl
  | .one => rfl
  | .tensor A P => by
    show CTy.tensor A.dv.dv P.dc.dc = .tensor A P
    rw [VTy.proof_dv_dv A, CTy.proof_dc_dc P]
  | .arr A P => by
    show CTy.arr A.dv.dv P.dc.dc = .arr A P
    rw [VTy.proof_dv_dv A, CTy.proof_dc_dc P]
  | .with_ P Q => by
    show CTy.with_ P.dc.dc Q.dc.dc = .with_ P Q
    rw [CTy.proof_dc_dc P, CTy.proof_dc_dc Q]
  | .top => rfl
  | .oplus P Q => by
    show CTy.oplus P.dc.dc Q.dc.dc = .oplus P Q
    rw [CTy.proof_dc_dc P, CTy.proof_dc_dc Q]
  | .empty => rfl
end

@[local simp]
theorem proof_dv_ofTy : (A : Ty B) → (ofTy A).dv = ofTy A
  | .base _ => rfl
  | .unit => rfl
  | .prod A A' => by
    show VTy.prod (ofTy A).dv (ofTy A').dv = .prod (ofTy A) (ofTy A')
    rw [proof_dv_ofTy A, proof_dv_ofTy A']
  | .zero => rfl
  | .sum A A' => by
    show VTy.sum (ofTy A).dv (ofTy A').dv = .sum (ofTy A) (ofTy A')
    rw [proof_dv_ofTy A, proof_dv_ofTy A']

@[local simp] theorem RTy.proof_dl_ret (A : VTy B) : (RTy.ret A).dl = .arr A.dv := rfl

@[local simp] theorem RTy.proof_dl_oplus (S S' : RTy B) : (RTy.oplus S S').dl = .with_ S.dl S'.dl := rfl

@[local simp] theorem RTy.proof_dl_empty : (RTy.empty : RTy B).dl = .top := rfl

@[local simp] theorem LTy.proof_dr_arr (A : VTy B) : (LTy.arr A).dr = .ret A.dv := rfl

@[local simp] theorem LTy.proof_dr_with (L M : LTy B) : (LTy.with_ L M).dr = .oplus L.dr M.dr := rfl

@[local simp] theorem LTy.proof_dr_top : (LTy.top : LTy B).dr = .empty := rfl

theorem RTy.proof_dl_toC : (S : RTy B) → S.dl.toC = S.toC.dc
  | .ret _ => rfl
  | .oplus S S' => by
    show CTy.with_ S.dl.toC S'.dl.toC = .with_ S.toC.dc S'.toC.dc
    rw [RTy.proof_dl_toC S, RTy.proof_dl_toC S']
  | .empty => rfl

theorem LTy.proof_dr_toC : (L : LTy B) → L.dr.toC = L.toC.dc
  | .arr _ => rfl
  | .with_ L M => by
    show CTy.oplus L.dr.toC M.dr.toC = .oplus L.toC.dc M.toC.dc
    rw [LTy.proof_dr_toC L, LTy.proof_dr_toC M]
  | .top => rfl

theorem RTy.proof_dl_car : (S : RTy B) → S.dl.car = S.car.dv
  | .ret _ => rfl
  | .oplus S S' => by
    show VTy.sum S.dl.car S'.dl.car = .sum S.car.dv S'.car.dv
    rw [RTy.proof_dl_car S, RTy.proof_dl_car S']
  | .empty => rfl

theorem LTy.proof_dr_car : (L : LTy B) → L.dr.car = L.car.dv
  | .arr _ => rfl
  | .with_ L M => by
    show VTy.sum L.dr.car M.dr.car = .sum L.car.dv M.car.dv
    rw [LTy.proof_dr_car L, LTy.proof_dr_car M]
  | .top => rfl

@[local simp]
theorem RTy.proof_dl_dr : (S : RTy B) → S.dl.dr = S
  | .ret A => by
    show RTy.ret A.dv.dv = .ret A
    rw [VTy.proof_dv_dv]
  | .oplus S S' => by
    show RTy.oplus S.dl.dr S'.dl.dr = .oplus S S'
    rw [RTy.proof_dl_dr S, RTy.proof_dl_dr S']
  | .empty => rfl

@[local simp]
theorem LTy.proof_dr_dl : (L : LTy B) → L.dr.dl = L
  | .arr A => by
    show LTy.arr A.dv.dv = .arr A
    rw [VTy.proof_dv_dv]
  | .with_ L M => by
    show LTy.with_ L.dr.dl M.dr.dl = .with_ L M
    rw [LTy.proof_dr_dl L, LTy.proof_dr_dl M]
  | .top => rfl

end TypeClauses

variable {S : Sig}

@[local simp] theorem Ctx.proof_dv_nil : Ctx.dv ([] : Ctx S) = [] := rfl

@[local simp] theorem Ctx.proof_dv_cons (A : VTy S.Base) (Γ : Ctx S) :
    Ctx.dv (A :: Γ) = A.dv :: Ctx.dv Γ := rfl

@[local simp]
theorem Ctx.proof_dv_dv : (Γ : Ctx S) → Ctx.dv (Ctx.dv Γ) = Γ
  | [] => rfl
  | A :: Γ => by
    show A.dv.dv :: Ctx.dv (Ctx.dv Γ) = A :: Γ
    rw [VTy.proof_dv_dv, Ctx.proof_dv_dv Γ]

@[local simp] theorem Stoup.proof_dc_none : Stoup.dc (none : Stoup S) = .ans := rfl

@[local simp] theorem Stoup.proof_dc_some (P : CTy S.Base) : Stoup.dc (some P : Stoup S) = P.dc := rfl

@[local simp] theorem Var.proof_dv_z {Γ : Ctx S} {A : VTy S.Base} :
    (Var.z : Var (A :: Γ) A).dv = .z := rfl

@[local simp] theorem Var.proof_dv_s {Γ : Ctx S} {A B : VTy S.Base} (x : Var Γ A) :
    (Var.s (B := B) x).dv = .s x.dv := rfl

@[local simp] theorem Val.proof_cast_rfl {Γ : Ctx S} {A : VTy S.Base} (v : Val S Γ A) :
    v.cast rfl rfl = v := rfl

@[local simp] theorem Cmp.proof_cast_rfl {Γ : Ctx S} {Δ : Stoup S} {P : CTy S.Base} (t : Cmp S Γ Δ P) :
    t.cast rfl rfl rfl = t := rfl

@[local simp] theorem Val.proof_cast_cast {Γ Γ' Γ'' : Ctx S} {A A' A'' : VTy S.Base} (hΓ : Γ = Γ')
    (hA : A = A') (hΓ' : Γ' = Γ'') (hA' : A' = A'') (v : Val S Γ A) :
    (v.cast hΓ hA).cast hΓ' hA' = v.cast (hΓ.trans hΓ') (hA.trans hA') := by
  subst hΓ; subst hA; subst hΓ'; subst hA'; rfl

@[local simp] theorem Cmp.proof_cast_cast {Γ Γ' Γ'' : Ctx S} {Δ Δ' Δ'' : Stoup S} {P P' P'' : CTy S.Base}
    (hΓ : Γ = Γ') (hΔ : Δ = Δ') (hP : P = P') (hΓ' : Γ' = Γ'') (hΔ' : Δ' = Δ'') (hP' : P' = P'')
    (t : Cmp S Γ Δ P) :
    (t.cast hΓ hΔ hP).cast hΓ' hΔ' hP' = t.cast (hΓ.trans hΓ') (hΔ.trans hΔ') (hP.trans hP') := by
  subst hΓ; subst hΔ; subst hP; subst hΓ'; subst hΔ'; subst hP'; rfl

section At

variable {Γ Γ' : Ctx S} {Δ : Stoup S}

@[local simp] theorem Val.proof_popAt_rfl (p : S.POp) (v : Val S Γ (ofTy (S.psrc p))) :
    Val.popAt p rfl rfl v = .pop p v := rfl

@[local simp] theorem Cmp.proof_opdAt_rfl (f : S.EOp) (v : Val S Γ (ofTy (S.esrc f))) :
    Cmp.opdAt f rfl rfl v = .opd f v := rfl

@[local simp] theorem Cmp.proof_oplAt_rfl (f : S.EOp) (v : Val S Γ (ofTy (S.esrc f)))
    (t : Cmp S Γ Δ (.arr (ofTy (S.etrg f)) .ans)) : Cmp.oplAt f rfl rfl v t = .opl f v t := rfl

@[local simp] theorem Cmp.proof_iterAt_rfl {S₁ S₂ : RTy S.Base} (s : Cmp S Γ Δ S₁.toC)
    (t : Cmp S Γ (some S₁.toC) (.oplus S₂.toC S₁.toC)) :
    Cmp.iterAt (S₁ := S₁) (S₂ := S₂) rfl rfl s t = .iter s t := rfl

@[local simp] theorem Cmp.proof_fixAt_rfl {L M : LTy S.Base} (s : Cmp S Γ Δ L.toC)
    (t : Cmp S Γ (some (.with_ L.toC M.toC)) M.toC) :
    Cmp.fixAt (L := L) (M := M) rfl rfl s t = .fix s t := rfl

@[local simp] theorem Val.proof_popAt_ren (p : S.POp) {A B : VTy S.Base} (hA : ofTy (S.psrc p) = A)
    (hB : ofTy (S.ptrg p) = B) (v : Val S Γ A) (ρ : Ren Γ Γ') :
    (Val.popAt p hA hB v).ren ρ = Val.popAt p hA hB (v.ren ρ) := by
  subst hA; subst hB; rfl

@[local simp] theorem Cmp.proof_opdAt_ren (f : S.EOp) {A B : VTy S.Base} (hA : ofTy (S.esrc f) = A)
    (hB : ofTy (S.etrg f) = B) (v : Val S Γ A) (ρ : Ren Γ Γ') :
    (Cmp.opdAt f hA hB v).ren ρ = Cmp.opdAt f hA hB (v.ren ρ) := by
  subst hA; subst hB; rfl

@[local simp] theorem Cmp.proof_oplAt_ren (f : S.EOp) {A B : VTy S.Base} (hA : ofTy (S.esrc f) = A)
    (hB : ofTy (S.etrg f) = B) (v : Val S Γ A) (t : Cmp S Γ Δ (.arr B .ans)) (ρ : Ren Γ Γ') :
    (Cmp.oplAt f hA hB v t).ren ρ = Cmp.oplAt f hA hB (v.ren ρ) (t.ren ρ) := by
  subst hA; subst hB; rfl

@[local simp] theorem Cmp.proof_iterAt_ren {S₁ S₂ : RTy S.Base} {P₁ P₂ : CTy S.Base} (h₁ : S₁.toC = P₁)
    (h₂ : S₂.toC = P₂) (s : Cmp S Γ Δ P₁) (t : Cmp S Γ (some P₁) (.oplus P₂ P₁))
    (ρ : Ren Γ Γ') : (Cmp.iterAt h₁ h₂ s t).ren ρ = Cmp.iterAt h₁ h₂ (s.ren ρ) (t.ren ρ) := by
  subst h₁; subst h₂; rfl

@[local simp] theorem Cmp.proof_fixAt_ren {L M : LTy S.Base} {P Q : CTy S.Base} (hL : L.toC = P)
    (hM : M.toC = Q) (s : Cmp S Γ Δ P) (t : Cmp S Γ (some (.with_ P Q)) Q) (ρ : Ren Γ Γ') :
    (Cmp.fixAt hL hM s t).ren ρ = Cmp.fixAt hL hM (s.ren ρ) (t.ren ρ) := by
  subst hL; subst hM; rfl

@[local simp] theorem Val.proof_popAt_subst (p : S.POp) {A B : VTy S.Base} (hA : ofTy (S.psrc p) = A)
    (hB : ofTy (S.ptrg p) = B) (v : Val S Γ A) (σ : Subst Γ Γ') :
    (Val.popAt p hA hB v).subst σ = Val.popAt p hA hB (v.subst σ) := by
  subst hA; subst hB; rfl

@[local simp] theorem Cmp.proof_opdAt_subst (f : S.EOp) {A B : VTy S.Base} (hA : ofTy (S.esrc f) = A)
    (hB : ofTy (S.etrg f) = B) (v : Val S Γ A) (σ : Subst Γ Γ') :
    (Cmp.opdAt f hA hB v).subst σ = Cmp.opdAt f hA hB (v.subst σ) := by
  subst hA; subst hB; rfl

@[local simp] theorem Cmp.proof_oplAt_subst (f : S.EOp) {A B : VTy S.Base} (hA : ofTy (S.esrc f) = A)
    (hB : ofTy (S.etrg f) = B) (v : Val S Γ A) (t : Cmp S Γ Δ (.arr B .ans))
    (σ : Subst Γ Γ') :
    (Cmp.oplAt f hA hB v t).subst σ = Cmp.oplAt f hA hB (v.subst σ) (t.subst σ) := by
  subst hA; subst hB; rfl

@[local simp] theorem Cmp.proof_iterAt_subst {S₁ S₂ : RTy S.Base} {P₁ P₂ : CTy S.Base} (h₁ : S₁.toC = P₁)
    (h₂ : S₂.toC = P₂) (s : Cmp S Γ Δ P₁) (t : Cmp S Γ (some P₁) (.oplus P₂ P₁))
    (σ : Subst Γ Γ') :
    (Cmp.iterAt h₁ h₂ s t).subst σ = Cmp.iterAt h₁ h₂ (s.subst σ) (t.subst σ) := by
  subst h₁; subst h₂; rfl

@[local simp] theorem Cmp.proof_fixAt_subst {L M : LTy S.Base} {P Q : CTy S.Base} (hL : L.toC = P)
    (hM : M.toC = Q) (s : Cmp S Γ Δ P) (t : Cmp S Γ (some (.with_ P Q)) Q) (σ : Subst Γ Γ') :
    (Cmp.fixAt hL hM s t).subst σ = Cmp.fixAt hL hM (s.subst σ) (t.subst σ) := by
  subst hL; subst hM; rfl

@[local simp] theorem Cmp.proof_oplAt_ssubst (f : S.EOp) {A B : VTy S.Base} {P : CTy S.Base}
    (hA : ofTy (S.esrc f) = A) (hB : ofTy (S.etrg f) = B) (v : Val S Γ A)
    (u : Cmp S Γ (some P) (.arr B .ans)) (t : Cmp S Γ Δ P) :
    (Cmp.oplAt f hA hB v u).ssubst t = Cmp.oplAt f hA hB v (u.ssubst t) := by
  subst hA; subst hB; simp [Cmp.ssubst]

@[local simp] theorem Cmp.proof_iterAt_ssubst {S₁ S₂ : RTy S.Base} {P P₁ P₂ : CTy S.Base}
    (h₁ : S₁.toC = P₁) (h₂ : S₂.toC = P₂) (s : Cmp S Γ (some P) P₁)
    (b : Cmp S Γ (some P₁) (.oplus P₂ P₁)) (t : Cmp S Γ Δ P) :
    (Cmp.iterAt h₁ h₂ s b).ssubst t = Cmp.iterAt h₁ h₂ (s.ssubst t) b := by
  subst h₁; subst h₂; simp [Cmp.ssubst]

@[local simp] theorem Cmp.proof_fixAt_ssubst {L M : LTy S.Base} {P P₁ Q : CTy S.Base} (hL : L.toC = P₁)
    (hM : M.toC = Q) (s : Cmp S Γ (some P) P₁) (b : Cmp S Γ (some (.with_ P₁ Q)) Q)
    (t : Cmp S Γ Δ P) :
    (Cmp.fixAt hL hM s b).ssubst t = Cmp.fixAt hL hM (s.ssubst t) b := by
  subst hL; subst hM; simp [Cmp.ssubst]

end At

theorem Var.proof_dv_ext : {Γ : Ctx S} → {T : VTy S.Base → Type} →
    {f g : ∀ ⦃A : VTy S.Base⦄, Var (Ctx.dv Γ) A → T A} →
    (∀ ⦃A : VTy S.Base⦄ (x : Var Γ A), f x.dv = g x.dv) →
    ∀ ⦃A : VTy S.Base⦄ (x : Var (Ctx.dv Γ) A), f x = g x
  | [], _, _, _, _, _, x => nomatch x
  | _ :: _, _, _, _, h, _, .z => h .z
  | _ :: Γ, _, f, g, h, _, .s x =>
    Var.proof_dv_ext (Γ := Γ) (f := fun _ y => f (.s y)) (g := fun _ y => g (.s y))
      (fun _ y => h (.s y)) x

@[local simp] theorem Ren.proof_dv_apply : {Γ Γ' : Ctx S} → (ρ : Ren Γ Γ') → {A : VTy S.Base} →
    (x : Var Γ A) → ρ.dv x.dv = (ρ x).dv
  | _ :: _, _, _, _, .z => rfl
  | _ :: _, _, ρ, _, .s x => Ren.proof_dv_apply (fun _ z => ρ (.s z)) x

theorem Ren.proof_ext_dv {Γ Γ' : Ctx S} {ρ ρ' : Ren (Ctx.dv Γ) Γ'}
    (h : ∀ ⦃A : VTy S.Base⦄ (x : Var Γ A), ρ x.dv = ρ' x.dv) : ρ = ρ' :=
  funext fun _ => funext fun x => Var.proof_dv_ext (f := ρ) (g := ρ') h x

@[local simp] theorem Ren.proof_dv_id (Γ : Ctx S) : (Ren.id Γ).dv = Ren.id (Ctx.dv Γ) :=
  Ren.proof_ext_dv fun _ x => by rw [Ren.proof_dv_apply]; rfl

@[local simp] theorem Ren.proof_dv_wk {Γ : Ctx S} {A : VTy S.Base} :
    (Ren.wk : Ren Γ (A :: Γ)).dv = Ren.wk :=
  Ren.proof_ext_dv fun _ x => by rw [Ren.proof_dv_apply]; rfl

@[local simp] theorem Ren.proof_dv_comp {Γ Γ' Γ'' : Ctx S} (ρ : Ren Γ Γ') (ρ' : Ren Γ' Γ'') :
    (ρ.comp ρ').dv = ρ.dv.comp ρ'.dv :=
  Ren.proof_ext_dv fun _ x => by
    rw [Ren.proof_dv_apply]
    show (ρ' (ρ x)).dv = ρ'.dv (ρ.dv x.dv)
    rw [Ren.proof_dv_apply, Ren.proof_dv_apply]

@[local simp] theorem Ren.proof_dv_lift {Γ Γ' : Ctx S} {A : VTy S.Base} (ρ : Ren Γ Γ') :
    (ρ.lift (A := A)).dv = ρ.dv.lift :=
  Ren.proof_ext_dv (Γ := A :: Γ) fun _ x => by
    rw [Ren.proof_dv_apply]
    cases x with
    | z => rfl
    | s x =>
      show Var.s (ρ x).dv = Var.s (ρ.dv x.dv)
      rw [Ren.proof_dv_apply]

end EEC

end SSA
