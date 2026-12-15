module

public import Silmaril.SSA.Krishnaswami.EEC.Dual.Defs
import Silmaril.Proofs.SSA.Krishnaswami.EEC.Dual.Part1

/- Neel Krishnaswami · ssa-v2 · lean/SSA/EEC/Dual.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

namespace EEC

section TypeClauses

variable {B : Type}

/-- `Aᵛᵛ = A` (notes §4.1). -/
@[simp]
theorem VTy.dv_dv : (A : VTy B) → A.dv.dv = A :=
  VTy.proof_dv_dv
/-- `Pᶜᶜ = P` (notes §4.1). -/
@[simp]
theorem CTy.dc_dc : (P : CTy B) → P.dc.dc = P :=
  CTy.proof_dc_dc

/-- Data types are fixed: `Dᵛ = D` (notes §4.1). -/
@[simp]
theorem dv_ofTy : (A : Ty B) → (ofTy A).dv = ofTy A :=
  proof_dv_ofTy

@[simp] theorem RTy.dl_ret (A : VTy B) : (RTy.ret A).dl = .arr A.dv :=
  RTy.proof_dl_ret A

@[simp] theorem RTy.dl_oplus (S S' : RTy B) : (RTy.oplus S S').dl = .with_ S.dl S'.dl :=
  RTy.proof_dl_oplus S S'

@[simp] theorem RTy.dl_empty : (RTy.empty : RTy B).dl = .top :=
  RTy.proof_dl_empty

@[simp] theorem LTy.dr_arr (A : VTy B) : (LTy.arr A).dr = .ret A.dv :=
  LTy.proof_dr_arr A

@[simp] theorem LTy.dr_with (L M : LTy B) : (LTy.with_ L M).dr = .oplus L.dr M.dr :=
  LTy.proof_dr_with L M

@[simp] theorem LTy.dr_top : (LTy.top : LTy B).dr = .empty :=
  LTy.proof_dr_top

/-- The translation of a returner type, as a computation type, is its label type. -/
theorem RTy.dl_toC : (S : RTy B) → S.dl.toC = S.toC.dc :=
  RTy.proof_dl_toC

/-- The translation of a label type, as a computation type, is its returner type. -/
theorem LTy.dr_toC : (L : LTy B) → L.dr.toC = L.toC.dc :=
  LTy.proof_dr_toC

/-- `|Sᶜ| = |S|ᵛ`. -/
theorem RTy.dl_car : (S : RTy B) → S.dl.car = S.car.dv :=
  RTy.proof_dl_car

/-- `|Lᶜ| = |L|ᵛ`. -/
theorem LTy.dr_car : (L : LTy B) → L.dr.car = L.car.dv :=
  LTy.proof_dr_car

@[simp]
theorem RTy.dl_dr : (S : RTy B) → S.dl.dr = S :=
  RTy.proof_dl_dr

@[simp]
theorem LTy.dr_dl : (L : LTy B) → L.dr.dl = L :=
  LTy.proof_dr_dl

end TypeClauses

variable {S : Sig}

@[simp] theorem Ctx.dv_nil : Ctx.dv ([] : Ctx S) = [] :=
  Ctx.proof_dv_nil

@[simp] theorem Ctx.dv_cons (A : VTy S.Base) (Γ : Ctx S) :
    Ctx.dv (A :: Γ) = A.dv :: Ctx.dv Γ :=
  Ctx.proof_dv_cons A Γ

@[simp]
theorem Ctx.dv_dv : (Γ : Ctx S) → Ctx.dv (Ctx.dv Γ) = Γ :=
  Ctx.proof_dv_dv

@[simp] theorem Stoup.dc_none : Stoup.dc (none : Stoup S) = .ans :=
  Stoup.proof_dc_none

@[simp] theorem Stoup.dc_some (P : CTy S.Base) : Stoup.dc (some P : Stoup S) = P.dc :=
  Stoup.proof_dc_some P

@[simp] theorem Var.dv_z {Γ : Ctx S} {A : VTy S.Base} :
    (Var.z : Var (A :: Γ) A).dv = .z :=
  Var.proof_dv_z

@[simp] theorem Var.dv_s {Γ : Ctx S} {A B : VTy S.Base} (x : Var Γ A) :
    (Var.s (B := B) x).dv = .s x.dv :=
  Var.proof_dv_s x

@[simp] theorem Val.cast_rfl {Γ : Ctx S} {A : VTy S.Base} (v : Val S Γ A) :
    v.cast rfl rfl = v :=
  Val.proof_cast_rfl v

@[simp] theorem Cmp.cast_rfl {Γ : Ctx S} {Δ : Stoup S} {P : CTy S.Base} (t : Cmp S Γ Δ P) :
    t.cast rfl rfl rfl = t :=
  Cmp.proof_cast_rfl t

theorem Val.cast_heq {Γ Γ' : Ctx S} {A A' : VTy S.Base} (hΓ : Γ = Γ') (hA : A = A')
    (v : Val S Γ A) : HEq (v.cast hΓ hA) v := by
  subst hΓ; subst hA; rfl

theorem Cmp.cast_heq {Γ Γ' : Ctx S} {Δ Δ' : Stoup S} {P P' : CTy S.Base} (hΓ : Γ = Γ')
    (hΔ : Δ = Δ') (hP : P = P') (t : Cmp S Γ Δ P) : HEq (t.cast hΓ hΔ hP) t := by
  subst hΓ; subst hΔ; subst hP; rfl

@[simp] theorem Val.cast_cast {Γ Γ' Γ'' : Ctx S} {A A' A'' : VTy S.Base} (hΓ : Γ = Γ')
    (hA : A = A') (hΓ' : Γ' = Γ'') (hA' : A' = A'') (v : Val S Γ A) :
    (v.cast hΓ hA).cast hΓ' hA' = v.cast (hΓ.trans hΓ') (hA.trans hA') :=
  Val.proof_cast_cast hΓ hA hΓ' hA' v

@[simp] theorem Cmp.cast_cast {Γ Γ' Γ'' : Ctx S} {Δ Δ' Δ'' : Stoup S} {P P' P'' : CTy S.Base}
    (hΓ : Γ = Γ') (hΔ : Δ = Δ') (hP : P = P') (hΓ' : Γ' = Γ'') (hΔ' : Δ' = Δ'') (hP' : P' = P'')
    (t : Cmp S Γ Δ P) :
    (t.cast hΓ hΔ hP).cast hΓ' hΔ' hP' = t.cast (hΓ.trans hΓ') (hΔ.trans hΔ') (hP.trans hP') :=
  Cmp.proof_cast_cast hΓ hΔ hP hΓ' hΔ' hP' t

/-- A transported value is characterized by heterogeneous equality. -/
theorem Val.cast_eq_iff_heq {Γ Γ' : Ctx S} {A A' : VTy S.Base} (hΓ : Γ = Γ') (hA : A = A')
    (v : Val S Γ A) (w : Val S Γ' A') : v.cast hΓ hA = w ↔ HEq v w := by
  subst hΓ; subst hA; simp

/-- A transported computation is characterized by heterogeneous equality. -/
theorem Cmp.cast_eq_iff_heq {Γ Γ' : Ctx S} {Δ Δ' : Stoup S} {P P' : CTy S.Base} (hΓ : Γ = Γ')
    (hΔ : Δ = Δ') (hP : P = P') (t : Cmp S Γ Δ P) (u : Cmp S Γ' Δ' P') :
    t.cast hΓ hΔ hP = u ↔ HEq t u := by
  subst hΓ; subst hΔ; subst hP; simp

/-- Transport along equations between types commutes with renaming. -/
theorem Val.cast_ren {Γ Γ' : Ctx S} {A A' : VTy S.Base} (hA : A = A') (ρ : Ren Γ Γ')
    (v : Val S Γ A) : (v.cast rfl hA).ren ρ = (v.ren ρ).cast rfl hA := by
  subst hA; rfl

theorem Cmp.cast_ren {Γ Γ' : Ctx S} {Δ Δ' : Stoup S} {P P' : CTy S.Base} (hΔ : Δ = Δ')
    (hP : P = P') (ρ : Ren Γ Γ') (t : Cmp S Γ Δ P) :
    (t.cast rfl hΔ hP).ren ρ = (t.ren ρ).cast rfl hΔ hP := by
  subst hΔ; subst hP; rfl

/-- Transport along equations between types commutes with substitution. -/
theorem Val.cast_subst {Γ Γ' : Ctx S} {A A' : VTy S.Base} (hA : A = A') (σ : Subst Γ Γ')
    (v : Val S Γ A) : (v.cast rfl hA).subst σ = (v.subst σ).cast rfl hA := by
  subst hA; rfl

theorem Cmp.cast_subst {Γ Γ' : Ctx S} {Δ Δ' : Stoup S} {P P' : CTy S.Base} (hΔ : Δ = Δ')
    (hP : P = P') (σ : Subst Γ Γ') (t : Cmp S Γ Δ P) :
    (t.cast rfl hΔ hP).subst σ = (t.subst σ).cast rfl hΔ hP := by
  subst hΔ; subst hP; rfl

/-- Substitution for the stoup, across a transport of the type of the stoup variable. -/
theorem Cmp.cast_ssubst {Γ : Ctx S} {Δ : Stoup S} {P P' Q Q' : CTy S.Base} (hP : P = P')
    (hQ : Q = Q') (u : Cmp S Γ (some P) Q) (t : Cmp S Γ Δ P') :
    (u.cast rfl (congrArg some hP) hQ).ssubst t =
      (u.ssubst (t.cast rfl rfl hP.symm)).cast rfl rfl hQ := by
  subst hP; subst hQ; rfl

section At

variable {Γ Γ' : Ctx S} {Δ : Stoup S}

@[simp] theorem Val.popAt_rfl (p : S.POp) (v : Val S Γ (ofTy (S.psrc p))) :
    Val.popAt p rfl rfl v = .pop p v :=
  Val.proof_popAt_rfl p v

@[simp] theorem Cmp.opdAt_rfl (f : S.EOp) (v : Val S Γ (ofTy (S.esrc f))) :
    Cmp.opdAt f rfl rfl v = .opd f v :=
  Cmp.proof_opdAt_rfl f v

@[simp] theorem Cmp.oplAt_rfl (f : S.EOp) (v : Val S Γ (ofTy (S.esrc f)))
    (t : Cmp S Γ Δ (.arr (ofTy (S.etrg f)) .ans)) : Cmp.oplAt f rfl rfl v t = .opl f v t :=
  Cmp.proof_oplAt_rfl f v t

@[simp] theorem Cmp.iterAt_rfl {S₁ S₂ : RTy S.Base} (s : Cmp S Γ Δ S₁.toC)
    (t : Cmp S Γ (some S₁.toC) (.oplus S₂.toC S₁.toC)) :
    Cmp.iterAt (S₁ := S₁) (S₂ := S₂) rfl rfl s t = .iter s t :=
  Cmp.proof_iterAt_rfl s t

@[simp] theorem Cmp.fixAt_rfl {L M : LTy S.Base} (s : Cmp S Γ Δ L.toC)
    (t : Cmp S Γ (some (.with_ L.toC M.toC)) M.toC) :
    Cmp.fixAt (L := L) (M := M) rfl rfl s t = .fix s t :=
  Cmp.proof_fixAt_rfl s t

/-- `popAt` is `pop` between two transports. -/
theorem Val.popAt_eq_cast (p : S.POp) {A B : VTy S.Base} (hA : ofTy (S.psrc p) = A)
    (hB : ofTy (S.ptrg p) = B) (v : Val S Γ A) :
    Val.popAt p hA hB v = (Val.pop p (v.cast rfl hA.symm)).cast rfl hB := by
  subst hA; subst hB; rfl

theorem Cmp.opdAt_eq_cast (f : S.EOp) {A B : VTy S.Base} (hA : ofTy (S.esrc f) = A)
    (hB : ofTy (S.etrg f) = B) (v : Val S Γ A) :
    Cmp.opdAt f hA hB v = (Cmp.opd f (v.cast rfl hA.symm)).cast rfl rfl (congrArg CTy.F hB) := by
  subst hA; subst hB; rfl

theorem Cmp.oplAt_eq_cast (f : S.EOp) {A B : VTy S.Base} (hA : ofTy (S.esrc f) = A)
    (hB : ofTy (S.etrg f) = B) (v : Val S Γ A) (t : Cmp S Γ Δ (.arr B .ans)) :
    Cmp.oplAt f hA hB v t =
      Cmp.opl f (v.cast rfl hA.symm) (t.cast rfl rfl (congrArg (CTy.arr · .ans) hB.symm)) := by
  subst hA; subst hB; rfl

theorem Cmp.iterAt_eq_cast {S₁ S₂ : RTy S.Base} {P₁ P₂ : CTy S.Base} (h₁ : S₁.toC = P₁)
    (h₂ : S₂.toC = P₂) (s : Cmp S Γ Δ P₁) (t : Cmp S Γ (some P₁) (.oplus P₂ P₁)) :
    Cmp.iterAt h₁ h₂ s t =
      (Cmp.iter (s.cast rfl rfl h₁.symm)
        (t.cast rfl (congrArg some h₁.symm) (by rw [h₁, h₂]))).cast
        rfl rfl h₂ := by
  subst h₁; subst h₂; rfl

theorem Cmp.fixAt_eq_cast {L M : LTy S.Base} {P Q : CTy S.Base} (hL : L.toC = P)
    (hM : M.toC = Q) (s : Cmp S Γ Δ P) (t : Cmp S Γ (some (.with_ P Q)) Q) :
    Cmp.fixAt hL hM s t =
      (Cmp.fix (s.cast rfl rfl hL.symm)
        (t.cast rfl (by rw [hL, hM]) hM.symm)).cast
        rfl rfl hM := by
  subst hL; subst hM; rfl

/-! ### Renaming -/

@[simp] theorem Val.popAt_ren (p : S.POp) {A B : VTy S.Base} (hA : ofTy (S.psrc p) = A)
    (hB : ofTy (S.ptrg p) = B) (v : Val S Γ A) (ρ : Ren Γ Γ') :
    (Val.popAt p hA hB v).ren ρ = Val.popAt p hA hB (v.ren ρ) :=
  Val.proof_popAt_ren p hA hB v ρ

@[simp] theorem Cmp.opdAt_ren (f : S.EOp) {A B : VTy S.Base} (hA : ofTy (S.esrc f) = A)
    (hB : ofTy (S.etrg f) = B) (v : Val S Γ A) (ρ : Ren Γ Γ') :
    (Cmp.opdAt f hA hB v).ren ρ = Cmp.opdAt f hA hB (v.ren ρ) :=
  Cmp.proof_opdAt_ren f hA hB v ρ

@[simp] theorem Cmp.oplAt_ren (f : S.EOp) {A B : VTy S.Base} (hA : ofTy (S.esrc f) = A)
    (hB : ofTy (S.etrg f) = B) (v : Val S Γ A) (t : Cmp S Γ Δ (.arr B .ans)) (ρ : Ren Γ Γ') :
    (Cmp.oplAt f hA hB v t).ren ρ = Cmp.oplAt f hA hB (v.ren ρ) (t.ren ρ) :=
  Cmp.proof_oplAt_ren f hA hB v t ρ

@[simp] theorem Cmp.iterAt_ren {S₁ S₂ : RTy S.Base} {P₁ P₂ : CTy S.Base} (h₁ : S₁.toC = P₁)
    (h₂ : S₂.toC = P₂) (s : Cmp S Γ Δ P₁) (t : Cmp S Γ (some P₁) (.oplus P₂ P₁))
    (ρ : Ren Γ Γ') : (Cmp.iterAt h₁ h₂ s t).ren ρ = Cmp.iterAt h₁ h₂ (s.ren ρ) (t.ren ρ) :=
  Cmp.proof_iterAt_ren h₁ h₂ s t ρ

@[simp] theorem Cmp.fixAt_ren {L M : LTy S.Base} {P Q : CTy S.Base} (hL : L.toC = P)
    (hM : M.toC = Q) (s : Cmp S Γ Δ P) (t : Cmp S Γ (some (.with_ P Q)) Q) (ρ : Ren Γ Γ') :
    (Cmp.fixAt hL hM s t).ren ρ = Cmp.fixAt hL hM (s.ren ρ) (t.ren ρ) :=
  Cmp.proof_fixAt_ren hL hM s t ρ

/-! ### Substitution -/

@[simp] theorem Val.popAt_subst (p : S.POp) {A B : VTy S.Base} (hA : ofTy (S.psrc p) = A)
    (hB : ofTy (S.ptrg p) = B) (v : Val S Γ A) (σ : Subst Γ Γ') :
    (Val.popAt p hA hB v).subst σ = Val.popAt p hA hB (v.subst σ) :=
  Val.proof_popAt_subst p hA hB v σ

@[simp] theorem Cmp.opdAt_subst (f : S.EOp) {A B : VTy S.Base} (hA : ofTy (S.esrc f) = A)
    (hB : ofTy (S.etrg f) = B) (v : Val S Γ A) (σ : Subst Γ Γ') :
    (Cmp.opdAt f hA hB v).subst σ = Cmp.opdAt f hA hB (v.subst σ) :=
  Cmp.proof_opdAt_subst f hA hB v σ

@[simp] theorem Cmp.oplAt_subst (f : S.EOp) {A B : VTy S.Base} (hA : ofTy (S.esrc f) = A)
    (hB : ofTy (S.etrg f) = B) (v : Val S Γ A) (t : Cmp S Γ Δ (.arr B .ans))
    (σ : Subst Γ Γ') :
    (Cmp.oplAt f hA hB v t).subst σ = Cmp.oplAt f hA hB (v.subst σ) (t.subst σ) :=
  Cmp.proof_oplAt_subst f hA hB v t σ

@[simp] theorem Cmp.iterAt_subst {S₁ S₂ : RTy S.Base} {P₁ P₂ : CTy S.Base} (h₁ : S₁.toC = P₁)
    (h₂ : S₂.toC = P₂) (s : Cmp S Γ Δ P₁) (t : Cmp S Γ (some P₁) (.oplus P₂ P₁))
    (σ : Subst Γ Γ') :
    (Cmp.iterAt h₁ h₂ s t).subst σ = Cmp.iterAt h₁ h₂ (s.subst σ) (t.subst σ) :=
  Cmp.proof_iterAt_subst h₁ h₂ s t σ

@[simp] theorem Cmp.fixAt_subst {L M : LTy S.Base} {P Q : CTy S.Base} (hL : L.toC = P)
    (hM : M.toC = Q) (s : Cmp S Γ Δ P) (t : Cmp S Γ (some (.with_ P Q)) Q) (σ : Subst Γ Γ') :
    (Cmp.fixAt hL hM s t).subst σ = Cmp.fixAt hL hM (s.subst σ) (t.subst σ) :=
  Cmp.proof_fixAt_subst hL hM s t σ

/-! ### Substitution for the stoup -/

@[simp] theorem Cmp.oplAt_ssubst (f : S.EOp) {A B : VTy S.Base} {P : CTy S.Base}
    (hA : ofTy (S.esrc f) = A) (hB : ofTy (S.etrg f) = B) (v : Val S Γ A)
    (u : Cmp S Γ (some P) (.arr B .ans)) (t : Cmp S Γ Δ P) :
    (Cmp.oplAt f hA hB v u).ssubst t = Cmp.oplAt f hA hB v (u.ssubst t) :=
  Cmp.proof_oplAt_ssubst f hA hB v u t

@[simp] theorem Cmp.iterAt_ssubst {S₁ S₂ : RTy S.Base} {P P₁ P₂ : CTy S.Base}
    (h₁ : S₁.toC = P₁) (h₂ : S₂.toC = P₂) (s : Cmp S Γ (some P) P₁)
    (b : Cmp S Γ (some P₁) (.oplus P₂ P₁)) (t : Cmp S Γ Δ P) :
    (Cmp.iterAt h₁ h₂ s b).ssubst t = Cmp.iterAt h₁ h₂ (s.ssubst t) b :=
  Cmp.proof_iterAt_ssubst h₁ h₂ s b t

@[simp] theorem Cmp.fixAt_ssubst {L M : LTy S.Base} {P P₁ Q : CTy S.Base} (hL : L.toC = P₁)
    (hM : M.toC = Q) (s : Cmp S Γ (some P) P₁) (b : Cmp S Γ (some (.with_ P₁ Q)) Q)
    (t : Cmp S Γ Δ P) :
    (Cmp.fixAt hL hM s b).ssubst t = Cmp.fixAt hL hM (s.ssubst t) b :=
  Cmp.proof_fixAt_ssubst hL hM s b t

end At

/-! ## The translation on terms (proofs.md §7.1)

The stoup variable `k` of a translated computation is the stoup variable of the syntax, so the
renamings `tᶜ[k'/k]` of the clauses are the identity, and `tᶜ[N/k]` is `tᶜ.ssubst N`. -/

mutual
/-- `vᵛ`: if `Γ ⊢ v : A` then `Γᵛ ⊢ vᵛ : Aᵛ` (proofs.md §7.1, §7.3). -/
def Val.dv : {Γ : Ctx S} → {A : VTy S.Base} → Val S Γ A → Val S (Ctx.dv Γ) A.dv
  | _, _, .var x => .var x.dv
  | _, _, .unit => .unit
  | _, _, .pair v w => .pair v.dv w.dv
  | _, _, .pop p v => .popAt p (dv_ofTy _).symm (dv_ofTy _).symm v.dv
  | _, _, .inl v => .inl v.dv
  | _, _, .inr v => .inr v.dv
  | _, _, .llam t => .llam t.dc
  | _, _, .let_ v w => .let_ v.dv w.dv
  | _, _, .letpair v w => .letpair v.dv w.dv
  | _, _, .case v w w' => .case v.dv w.dv w'.dv
  | _, _, .abort v => .abort v.dv
/-- `tᶜ`: if `Γ | Δ ⊢ t : Q` then `Γᵛ | k : Qᶜ ⊢ tᶜ : Δᶜ` (proofs.md §7.1, §7.3). -/
def Cmp.dc : {Γ : Ctx S} → {Δ : Stoup S} → {Q : CTy S.Base} → Cmp S Γ Δ Q →
    Cmp S (Ctx.dv Γ) (some Q.dc) (Stoup.dc Δ)
  | _, _, _, .let_ v t => .let_ v.dv t.dc
  | _, _, _, .letpair v t => .letpair v.dv t.dc
  | _, _, _, .case v t u => .case v.dv t.dc u.dc
  | _, _, _, .abort v => .abort v.dv
  | _, _, _, .stoup => .stoup
  | _, _, _, .lapp v t => t.dc.ssubst (.lapp v.dv .stoup)
  | _, _, _, .slet t u => .slet u.dc t.dc
  | _, _, _, .star => .stoup
  | _, _, _, .letstar t u => t.dc.ssubst u.dc
  | _, _, _, .tens v t => t.dc.ssubst (.app .stoup v.dv)
  | _, _, _, .lettens t u => t.dc.ssubst (.lam u.dc)
  | _, _, _, .lam t => .lettens .stoup t.dc
  | _, _, _, .app t v => t.dc.ssubst (.tens v.dv .stoup)
  | _, _, _, .pair t u => .match_ .stoup t.dc u.dc
  | _, _, _, .fst t => t.dc.ssubst (.inl .stoup)
  | _, _, _, .snd t => t.dc.ssubst (.inr .stoup)
  | _, _, _, .top => .absurd .stoup
  | _, _, _, .inl t => t.dc.ssubst (.fst .stoup)
  | _, _, _, .inr t => t.dc.ssubst (.snd .stoup)
  | _, _, _, .match_ t u₁ u₂ => t.dc.ssubst (.pair u₁.dc u₂.dc)
  | _, _, _, .absurd t => t.dc.ssubst .top
  | _, _, _, .opd f v => .oplAt f (dv_ofTy _).symm (dv_ofTy _).symm v.dv .stoup
  | _, _, _, .opl f v t =>
      t.dc.ssubst (.letstar .stoup (.opdAt f (dv_ofTy _).symm (dv_ofTy _).symm v.dv))
  | _, _, _, .iter (S₁ := S₁) (S₂ := S₂) s t =>
      s.dc.ssubst (.fixAt (L := S₂.dl) (M := S₁.dl) S₂.dl_toC S₁.dl_toC .stoup t.dc)
  | _, _, _, .fix (L := L) (M := M) s t =>
      s.dc.ssubst (.iterAt (S₁ := M.dr) (S₂ := L.dr) M.dr_toC L.dr_toC .stoup t.dc)
end

/-! ### The clauses, as rewriting rules

Each holds by `rfl`. -/

section Clauses

variable {Γ : Ctx S} {Δ : Stoup S}

@[simp] theorem Val.dv_var {A : VTy S.Base} (x : Var Γ A) : (Val.var x).dv = .var x.dv := rfl

@[simp] theorem Val.dv_unit : (Val.unit : Val S Γ .unit).dv = .unit := rfl

@[simp] theorem Val.dv_pair {A B : VTy S.Base} (v : Val S Γ A) (w : Val S Γ B) :
    (Val.pair v w).dv = .pair v.dv w.dv := rfl

/-- `(p v)ᵛ ≡ p vᵛ`, at the types `(ofTy _)ᵛ`. -/
@[simp] theorem Val.dv_pop (p : S.POp) (v : Val S Γ (ofTy (S.psrc p))) :
    (Val.pop p v).dv = .popAt p (dv_ofTy _).symm (dv_ofTy _).symm v.dv := rfl

@[simp] theorem Val.dv_inl {A B : VTy S.Base} (v : Val S Γ A) :
    (Val.inl (B := B) v).dv = .inl v.dv := rfl

@[simp] theorem Val.dv_inr {A B : VTy S.Base} (v : Val S Γ B) :
    (Val.inr (A := A) v).dv = .inr v.dv := rfl

/-- `(λ°z. t)ᵛ ≡ λ°k. tᶜ` -/
@[simp] theorem Val.dv_llam {P Q : CTy S.Base} (t : Cmp S Γ (some P) Q) :
    (Val.llam t).dv = .llam t.dc := rfl

@[simp] theorem Val.dv_let {A C : VTy S.Base} (v : Val S Γ A) (w : Val S (A :: Γ) C) :
    (Val.let_ v w).dv = .let_ v.dv w.dv := rfl

@[simp] theorem Val.dv_letpair {A B C : VTy S.Base} (v : Val S Γ (.prod A B))
    (w : Val S (B :: A :: Γ) C) : (Val.letpair v w).dv = .letpair v.dv w.dv := rfl

@[simp] theorem Val.dv_case {A B C : VTy S.Base} (v : Val S Γ (.sum A B)) (w : Val S (A :: Γ) C)
    (w' : Val S (B :: Γ) C) : (Val.case v w w').dv = .case v.dv w.dv w'.dv := rfl

@[simp] theorem Val.dv_abort {C : VTy S.Base} (v : Val S Γ .zero) :
    (Val.abort (C := C) v).dv = .abort v.dv := rfl

@[simp] theorem Cmp.dc_let {A : VTy S.Base} {P : CTy S.Base} (v : Val S Γ A)
    (t : Cmp S (A :: Γ) Δ P) : (Cmp.let_ v t).dc = .let_ v.dv t.dc := rfl

@[simp] theorem Cmp.dc_letpair {A B : VTy S.Base} {P : CTy S.Base} (v : Val S Γ (.prod A B))
    (t : Cmp S (B :: A :: Γ) Δ P) : (Cmp.letpair v t).dc = .letpair v.dv t.dc := rfl

@[simp] theorem Cmp.dc_case {A B : VTy S.Base} {P : CTy S.Base} (v : Val S Γ (.sum A B))
    (t : Cmp S (A :: Γ) Δ P) (u : Cmp S (B :: Γ) Δ P) :
    (Cmp.case v t u).dc = .case v.dv t.dc u.dc := rfl

@[simp] theorem Cmp.dc_abort {P : CTy S.Base} (v : Val S Γ .zero) :
    (Cmp.abort (Δ := Δ) (P := P) v).dc = .abort v.dv := rfl

/-- `zᶜ ≡ k` -/
@[simp] theorem Cmp.dc_stoup {P : CTy S.Base} : (Cmp.stoup : Cmp S Γ (some P) P).dc = .stoup := rfl

/-- `(v[t])ᶜ ≡ tᶜ[vᵛ[k]/k]` -/
@[simp] theorem Cmp.dc_lapp {P Q : CTy S.Base} (v : Val S Γ (.lolli P Q)) (t : Cmp S Γ Δ P) :
    (Cmp.lapp v t).dc = t.dc.ssubst (.lapp v.dv .stoup) := rfl

/-- `(let z = t; u)ᶜ ≡ let k' = uᶜ; tᶜ[k'/k]` -/
@[simp] theorem Cmp.dc_slet {P Q : CTy S.Base} (t : Cmp S Γ Δ P) (u : Cmp S Γ (some P) Q) :
    (Cmp.slet t u).dc = .slet u.dc t.dc := rfl

/-- `∗ᶜ ≡ k` -/
@[simp] theorem Cmp.dc_star : (Cmp.star : Cmp S Γ none .one).dc = .stoup := rfl

/-- `(let ∗ = t; u)ᶜ ≡ tᶜ[uᶜ/k]` -/
@[simp] theorem Cmp.dc_letstar {P : CTy S.Base} (t : Cmp S Γ Δ .one) (u : Cmp S Γ none P) :
    (Cmp.letstar t u).dc = t.dc.ssubst u.dc := rfl

/-- `(F v ⊗ t)ᶜ ≡ tᶜ[k(vᵛ)/k]` -/
@[simp] theorem Cmp.dc_tens {A : VTy S.Base} {P : CTy S.Base} (v : Val S Γ A) (t : Cmp S Γ Δ P) :
    (Cmp.tens v t).dc = t.dc.ssubst (.app .stoup v.dv) := rfl

/-- `(let F x ⊗ z = t; u)ᶜ ≡ tᶜ[λx. uᶜ/k]` -/
@[simp] theorem Cmp.dc_lettens {A : VTy S.Base} {P Q : CTy S.Base} (t : Cmp S Γ Δ (.tensor A P))
    (u : Cmp S (A :: Γ) (some P) Q) : (Cmp.lettens t u).dc = t.dc.ssubst (.lam u.dc) := rfl

/-- `(λx. t)ᶜ ≡ let F x ⊗ k' = k; tᶜ[k'/k]` -/
@[simp] theorem Cmp.dc_lam {A : VTy S.Base} {P : CTy S.Base} (t : Cmp S (A :: Γ) Δ P) :
    (Cmp.lam t).dc = .lettens .stoup t.dc := rfl

/-- `(t(v))ᶜ ≡ tᶜ[F vᵛ ⊗ k/k]` -/
@[simp] theorem Cmp.dc_app {A : VTy S.Base} {P : CTy S.Base} (t : Cmp S Γ Δ (.arr A P))
    (v : Val S Γ A) : (Cmp.app t v).dc = t.dc.ssubst (.tens v.dv .stoup) := rfl

/-- `⟨t, u⟩ᶜ ≡ match k {inl k₁. tᶜ[k₁/k]; inr k₂. uᶜ[k₂/k]}` -/
@[simp] theorem Cmp.dc_pair {P Q : CTy S.Base} (t : Cmp S Γ Δ P) (u : Cmp S Γ Δ Q) :
    (Cmp.pair t u).dc = .match_ .stoup t.dc u.dc := rfl

/-- `(fst t)ᶜ ≡ tᶜ[inl k/k]` -/
@[simp] theorem Cmp.dc_fst {P Q : CTy S.Base} (t : Cmp S Γ Δ (.with_ P Q)) :
    (Cmp.fst t).dc = t.dc.ssubst (.inl .stoup) := rfl

/-- `(snd t)ᶜ ≡ tᶜ[inr k/k]` -/
@[simp] theorem Cmp.dc_snd {P Q : CTy S.Base} (t : Cmp S Γ Δ (.with_ P Q)) :
    (Cmp.snd t).dc = t.dc.ssubst (.inr .stoup) := rfl

/-- `⟨⟩ᶜ ≡ absurd k` -/
@[simp] theorem Cmp.dc_top : (Cmp.top : Cmp S Γ Δ .top).dc = .absurd .stoup := rfl

/-- `(inl t)ᶜ ≡ tᶜ[fst k/k]` -/
@[simp] theorem Cmp.dc_inl {P Q : CTy S.Base} (t : Cmp S Γ Δ P) :
    (Cmp.inl (Q := Q) t).dc = t.dc.ssubst (.fst .stoup) := rfl

/-- `(inr t)ᶜ ≡ tᶜ[snd k/k]` -/
@[simp] theorem Cmp.dc_inr {P Q : CTy S.Base} (t : Cmp S Γ Δ Q) :
    (Cmp.inr (P := P) t).dc = t.dc.ssubst (.snd .stoup) := rfl

/-- `(match t {inl z₁. u₁; inr z₂. u₂})ᶜ ≡ tᶜ[⟨u₁ᶜ, u₂ᶜ⟩/k]` -/
@[simp] theorem Cmp.dc_match {P Q Q' : CTy S.Base} (t : Cmp S Γ Δ (.oplus P Q))
    (u₁ : Cmp S Γ (some P) Q') (u₂ : Cmp S Γ (some Q) Q') :
    (Cmp.match_ t u₁ u₂).dc = t.dc.ssubst (.pair u₁.dc u₂.dc) := rfl

/-- `(absurd t)ᶜ ≡ tᶜ[⟨⟩/k]` -/
@[simp] theorem Cmp.dc_absurd {P : CTy S.Base} (t : Cmp S Γ Δ .empty) :
    (Cmp.absurd (P := P) t).dc = t.dc.ssubst .top := rfl

/-- `(f(v))ᶜ ≡ f(vᵛ; k)`, at the types `(ofTy _)ᵛ`. -/
@[simp] theorem Cmp.dc_opd (f : S.EOp) (v : Val S Γ (ofTy (S.esrc f))) :
    (Cmp.opd f v).dc = .oplAt f (dv_ofTy _).symm (dv_ofTy _).symm v.dv .stoup := rfl

/-- `(f(v; t))ᶜ ≡ tᶜ[(let ∗ = k; f(vᵛ))/k]`, at the types `(ofTy _)ᵛ`. -/
@[simp] theorem Cmp.dc_opl (f : S.EOp) (v : Val S Γ (ofTy (S.esrc f)))
    (t : Cmp S Γ Δ (.arr (ofTy (S.etrg f)) .ans)) :
    (Cmp.opl f v t).dc =
      t.dc.ssubst (.letstar .stoup (.opdAt f (dv_ofTy _).symm (dv_ofTy _).symm v.dv)) := rfl

/-- `(iter s (z. t))ᶜ ≡ sᶜ[fix k (k'. tᶜ[k'/k])/k]`, the fix at the label types `S₂.dl`, `S₁.dl`. -/
@[simp] theorem Cmp.dc_iter {S₁ S₂ : RTy S.Base} (s : Cmp S Γ Δ S₁.toC)
    (t : Cmp S Γ (some S₁.toC) (.oplus S₂.toC S₁.toC)) :
    (Cmp.iter s t).dc =
      s.dc.ssubst (.fixAt (L := S₂.dl) (M := S₁.dl) S₂.dl_toC S₁.dl_toC .stoup t.dc) := rfl

/-- `(fix s (k₀. t))ᶜ ≡ sᶜ[iter k (z. tᶜ[z/k])/k]`, the iter at the returner types `M.dr`,
`L.dr`. -/
@[simp] theorem Cmp.dc_fix {L M : LTy S.Base} (s : Cmp S Γ Δ L.toC)
    (t : Cmp S Γ (some (.with_ L.toC M.toC)) M.toC) :
    (Cmp.fix s t).dc =
      s.dc.ssubst (.iterAt (S₁ := M.dr) (S₂ := L.dr) M.dr_toC L.dr_toC .stoup t.dc) := rfl

/-! ### The derived forms (proofs.md §7.1)

`F v` is `F v ⊗ ∗` and `let F x = t; u` is `let F x ⊗ z = t; let ∗ = z; u` (proofs.md §0.1).  The
four clauses are identities of terms.  They are not `rfl` only because `Cmp.ssubst` is defined
by well-founded recursion. -/

/-- `(F v)ᶜ ≡ k(vᵛ)` -/
theorem Cmp.dc_ret {A : VTy S.Base} (v : Val S Γ A) :
    (Cmp.tens v .star).dc = .app .stoup v.dv := by
  simp [Cmp.ssubst]

/-- `(let F x = t; u)ᶜ ≡ tᶜ[λx. uᶜ/k]` -/
theorem Cmp.dc_letF {A : VTy S.Base} {Q : CTy S.Base} (t : Cmp S Γ Δ (.F A))
    (u : Cmp S (A :: Γ) none Q) :
    (Cmp.lettens t (.letstar .stoup u)).dc = t.dc.ssubst (.lam u.dc) := by
  simp [Cmp.ssubst]

/-- `(thunk t)ᵛ ≡ λ°k. tᶜ` -/
theorem Val.dv_thunk {P : CTy S.Base} (t : Cmp S Γ none P) : (Val.thunk t).dv = .llam t.dc := by
  simp [Cmp.ssubst]

/-- `(force v)ᶜ ≡ vᵛ[k]` -/
theorem Cmp.dc_force {P : CTy S.Base} (v : Val S Γ (.U P)) :
    (Cmp.force v).dc = .lapp v.dv .stoup := by
  simp [Cmp.ssubst]

/-! ### The translation of the term formers at propositionally equal types -/

theorem Val.dv_popAt (p : S.POp) {A B : VTy S.Base} (hA : ofTy (S.psrc p) = A)
    (hB : ofTy (S.ptrg p) = B) (v : Val S Γ A) :
    (Val.popAt p hA hB v).dv =
      .popAt p ((dv_ofTy _).symm.trans (congrArg VTy.dv hA))
        ((dv_ofTy _).symm.trans (congrArg VTy.dv hB)) v.dv := by
  subst hA; subst hB; rfl

theorem Cmp.dc_opdAt (f : S.EOp) {A B : VTy S.Base} (hA : ofTy (S.esrc f) = A)
    (hB : ofTy (S.etrg f) = B) (v : Val S Γ A) :
    (Cmp.opdAt f hA hB v).dc =
      .oplAt f ((dv_ofTy _).symm.trans (congrArg VTy.dv hA))
        ((dv_ofTy _).symm.trans (congrArg VTy.dv hB)) v.dv .stoup := by
  subst hA; subst hB; rfl

theorem Cmp.dc_oplAt (f : S.EOp) {A B : VTy S.Base} (hA : ofTy (S.esrc f) = A)
    (hB : ofTy (S.etrg f) = B) (v : Val S Γ A) (t : Cmp S Γ Δ (.arr B .ans)) :
    (Cmp.oplAt f hA hB v t).dc =
      t.dc.ssubst (.letstar .stoup (.opdAt f ((dv_ofTy _).symm.trans (congrArg VTy.dv hA))
        ((dv_ofTy _).symm.trans (congrArg VTy.dv hB)) v.dv)) := by
  subst hA; subst hB; rfl

theorem Cmp.dc_iterAt {S₁ S₂ : RTy S.Base} {P₁ P₂ : CTy S.Base} (h₁ : S₁.toC = P₁)
    (h₂ : S₂.toC = P₂) (s : Cmp S Γ Δ P₁) (t : Cmp S Γ (some P₁) (.oplus P₂ P₁)) :
    (Cmp.iterAt h₁ h₂ s t).dc =
      s.dc.ssubst (.fixAt (L := S₂.dl) (M := S₁.dl) (S₂.dl_toC.trans (congrArg CTy.dc h₂))
        (S₁.dl_toC.trans (congrArg CTy.dc h₁)) .stoup t.dc) := by
  subst h₁; subst h₂; rfl

theorem Cmp.dc_fixAt {L M : LTy S.Base} {P Q : CTy S.Base} (hL : L.toC = P) (hM : M.toC = Q)
    (s : Cmp S Γ Δ P) (t : Cmp S Γ (some (.with_ P Q)) Q) :
    (Cmp.fixAt hL hM s t).dc =
      s.dc.ssubst (.iterAt (S₁ := M.dr) (S₂ := L.dr) (M.dr_toC.trans (congrArg CTy.dc hM))
        (L.dr_toC.trans (congrArg CTy.dc hL)) .stoup t.dc) := by
  subst hL; subst hM; rfl

end Clauses

/-! ## Renamings and substitutions

The translation of a renaming and of a substitution, variable by variable.  They are what the
statement of proofs.md §7.4(a) for simultaneous substitutions needs:
`(v.subst σ).dv = v.dv.subst σ.dv`.  Only the facts that do not depend on that statement are
proved here; the statement itself is in `SSA/EEC/DualSubst.lean`. -/

/-- Every variable of `Γᵛ` is the translation of a variable of `Γ`: two families on the
variables of `Γᵛ` agree if they agree on the translated variables. -/
theorem Var.dv_ext : {Γ : Ctx S} → {T : VTy S.Base → Type} →
    {f g : ∀ ⦃A : VTy S.Base⦄, Var (Ctx.dv Γ) A → T A} →
    (∀ ⦃A : VTy S.Base⦄ (x : Var Γ A), f x.dv = g x.dv) →
    ∀ ⦃A : VTy S.Base⦄ (x : Var (Ctx.dv Γ) A), f x = g x :=
  @Var.proof_dv_ext S

/-- `σᵛ`: the translation of a substitution. -/
def Subst.dv : {Γ Γ' : Ctx S} → Subst Γ Γ' → Subst (Ctx.dv Γ) (Ctx.dv Γ')
  | [], _, _ => fun _ x => nomatch x
  | _ :: _, _, σ => fun _ x =>
    match x with
    | .z => (σ .z).dv
    | .s y => Subst.dv (fun _ z => σ (.s z)) y

@[simp] theorem Ren.dv_apply : {Γ Γ' : Ctx S} → (ρ : Ren Γ Γ') → {A : VTy S.Base} →
    (x : Var Γ A) → ρ.dv x.dv = (ρ x).dv :=
  @Ren.proof_dv_apply S

@[simp] theorem Subst.dv_apply : {Γ Γ' : Ctx S} → (σ : Subst Γ Γ') → {A : VTy S.Base} →
    (x : Var Γ A) → σ.dv x.dv = (σ x).dv
  | _ :: _, _, _, _, .z => rfl
  | _ :: _, _, σ, _, .s x => Subst.dv_apply (fun _ z => σ (.s z)) x

/-- Two renamings out of `Γᵛ` are equal if they agree on the translated variables. -/
theorem Ren.ext_dv {Γ Γ' : Ctx S} {ρ ρ' : Ren (Ctx.dv Γ) Γ'}
    (h : ∀ ⦃A : VTy S.Base⦄ (x : Var Γ A), ρ x.dv = ρ' x.dv) : ρ = ρ' :=
  Ren.proof_ext_dv h

/-- Two substitutions out of `Γᵛ` are equal if they agree on the translated variables. -/
theorem Subst.ext_dv {Γ Γ' : Ctx S} {σ σ' : Subst (Ctx.dv Γ) Γ'}
    (h : ∀ ⦃A : VTy S.Base⦄ (x : Var Γ A), σ x.dv = σ' x.dv) : σ = σ' :=
  funext fun _ => funext fun x => Var.dv_ext (f := σ) (g := σ') h x

@[simp] theorem Ren.dv_id (Γ : Ctx S) : (Ren.id Γ).dv = Ren.id (Ctx.dv Γ) :=
  Ren.proof_dv_id Γ

@[simp] theorem Ren.dv_wk {Γ : Ctx S} {A : VTy S.Base} :
    (Ren.wk : Ren Γ (A :: Γ)).dv = Ren.wk :=
  Ren.proof_dv_wk

@[simp] theorem Ren.dv_comp {Γ Γ' Γ'' : Ctx S} (ρ : Ren Γ Γ') (ρ' : Ren Γ' Γ'') :
    (ρ.comp ρ').dv = ρ.dv.comp ρ'.dv :=
  Ren.proof_dv_comp ρ ρ'

@[simp] theorem Ren.dv_lift {Γ Γ' : Ctx S} {A : VTy S.Base} (ρ : Ren Γ Γ') :
    (ρ.lift (A := A)).dv = ρ.dv.lift :=
  Ren.proof_dv_lift ρ

@[simp] theorem Subst.dv_id (Γ : Ctx S) : (Subst.id Γ).dv = Subst.id (Ctx.dv Γ) :=
  Subst.ext_dv fun _ x => by rw [Subst.dv_apply]; rfl

@[simp] theorem Subst.dv_wk {Γ : Ctx S} {A : VTy S.Base} :
    (Subst.wk : Subst Γ (A :: Γ)).dv = Subst.wk :=
  Subst.ext_dv fun _ x => by rw [Subst.dv_apply]; rfl

/-! ## The equational theory at propositionally equal types

Purity, the congruence rules and the iteration axioms of `SSA/EEC/Eqv.lean` for the five term
formers.  They are what the translation of an equation between instructions, loops or fixed
points is an instance of (proofs.md §7.5). -/

section AtEqv

variable {Γ : Ctx S} {Δ : Stoup S}

@[simp] theorem Val.isPure_cast {Γ' : Ctx S} {A A' : VTy S.Base} (hΓ : Γ = Γ') (hA : A = A')
    (v : Val S Γ A) : (v.cast hΓ hA).isPure = v.isPure := by
  subst hΓ; subst hA; rfl

@[simp] theorem Cmp.isPure_cast {Γ' : Ctx S} {Δ' : Stoup S} {P P' : CTy S.Base} (hΓ : Γ = Γ')
    (hΔ : Δ = Δ') (hP : P = P') (t : Cmp S Γ Δ P) : (t.cast hΓ hΔ hP).isPure = t.isPure := by
  subst hΓ; subst hΔ; subst hP; rfl

@[simp] theorem Val.isPure_popAt (p : S.POp) {A B : VTy S.Base} (hA : ofTy (S.psrc p) = A)
    (hB : ofTy (S.ptrg p) = B) (v : Val S Γ A) : (Val.popAt p hA hB v).isPure = v.isPure := by
  subst hA; subst hB; simp [Val.isPure]

@[simp] theorem Cmp.isPure_opdAt (f : S.EOp) {A B : VTy S.Base} (hA : ofTy (S.esrc f) = A)
    (hB : ofTy (S.etrg f) = B) (v : Val S Γ A) : (Cmp.opdAt f hA hB v).isPure = false := by
  subst hA; subst hB; simp [Cmp.isPure]

@[simp] theorem Cmp.isPure_oplAt (f : S.EOp) {A B : VTy S.Base} (hA : ofTy (S.esrc f) = A)
    (hB : ofTy (S.etrg f) = B) (v : Val S Γ A) (t : Cmp S Γ Δ (.arr B .ans)) :
    (Cmp.oplAt f hA hB v t).isPure = false := by
  subst hA; subst hB; simp [Cmp.isPure]

@[simp] theorem Cmp.isPure_iterAt {S₁ S₂ : RTy S.Base} {P₁ P₂ : CTy S.Base} (h₁ : S₁.toC = P₁)
    (h₂ : S₂.toC = P₂) (s : Cmp S Γ Δ P₁) (t : Cmp S Γ (some P₁) (.oplus P₂ P₁)) :
    (Cmp.iterAt h₁ h₂ s t).isPure = false := by
  subst h₁; subst h₂; simp [Cmp.isPure]

@[simp] theorem Cmp.isPure_fixAt {L M : LTy S.Base} {P Q : CTy S.Base} (hL : L.toC = P)
    (hM : M.toC = Q) (s : Cmp S Γ Δ P) (t : Cmp S Γ (some (.with_ P Q)) Q) :
    (Cmp.fixAt hL hM s t).isPure = false := by
  subst hL; subst hM; simp [Cmp.isPure]

variable (U : Side S)

/-- Equality is preserved by transport. -/
theorem VEq.cast {Γ' : Ctx S} {A A' : VTy S.Base} (hΓ : Γ = Γ') (hA : A = A') {v v' : Val S Γ A}
    (h : VEq U v v') : VEq U (v.cast hΓ hA) (v'.cast hΓ hA) := by
  subst hΓ; subst hA; exact h

theorem CEq.cast {Γ' : Ctx S} {Δ' : Stoup S} {P P' : CTy S.Base} (hΓ : Γ = Γ') (hΔ : Δ = Δ')
    (hP : P = P') {t t' : Cmp S Γ Δ P} (h : CEq U t t') :
    CEq U (t.cast hΓ hΔ hP) (t'.cast hΓ hΔ hP) := by
  subst hΓ; subst hΔ; subst hP; exact h

theorem VEq.popAt_congr (p : S.POp) {A B : VTy S.Base} (hA : ofTy (S.psrc p) = A)
    (hB : ofTy (S.ptrg p) = B) {v v' : Val S Γ A} (h : VEq U v v') :
    VEq U (Val.popAt p hA hB v) (Val.popAt p hA hB v') := by
  subst hA; subst hB; exact .pop_congr p h

theorem CEq.opdAt_congr (f : S.EOp) {A B : VTy S.Base} (hA : ofTy (S.esrc f) = A)
    (hB : ofTy (S.etrg f) = B) {v v' : Val S Γ A} (h : VEq U v v') :
    CEq U (Cmp.opdAt f hA hB v) (Cmp.opdAt f hA hB v') := by
  subst hA; subst hB; exact .opd_congr f h

theorem CEq.oplAt_congr (f : S.EOp) {A B : VTy S.Base} (hA : ofTy (S.esrc f) = A)
    (hB : ofTy (S.etrg f) = B) {v v' : Val S Γ A} {t t' : Cmp S Γ Δ (.arr B .ans)}
    (h : VEq U v v') (h' : CEq U t t') :
    CEq U (Cmp.oplAt f hA hB v t) (Cmp.oplAt f hA hB v' t') := by
  subst hA; subst hB; exact .opl_congr f h h'

theorem CEq.iterAt_congr {S₁ S₂ : RTy S.Base} {P₁ P₂ : CTy S.Base} (h₁ : S₁.toC = P₁)
    (h₂ : S₂.toC = P₂) {s s' : Cmp S Γ Δ P₁} {t t' : Cmp S Γ (some P₁) (.oplus P₂ P₁)}
    (hs : CEq U s s') (ht : CEq U t t') :
    CEq U (Cmp.iterAt h₁ h₂ s t) (Cmp.iterAt h₁ h₂ s' t') := by
  subst h₁; subst h₂; exact .iter_congr hs ht

theorem CEq.fixAt_congr {L M : LTy S.Base} {P Q : CTy S.Base} (hL : L.toC = P) (hM : M.toC = Q)
    {s s' : Cmp S Γ Δ P} {t t' : Cmp S Γ (some (.with_ P Q)) Q} (hs : CEq U s s')
    (ht : CEq U t t') : CEq U (Cmp.fixAt hL hM s t) (Cmp.fixAt hL hM s' t') := by
  subst hL; subst hM; exact .fix_congr hs ht

/-- iter-β at propositionally equal types. -/
theorem CEq.iterAt_beta {S₁ S₂ : RTy S.Base} {P₁ P₂ : CTy S.Base} (h₁ : S₁.toC = P₁)
    (h₂ : S₂.toC = P₂) (s : Cmp S Γ Δ P₁) (t : Cmp S Γ (some P₁) (.oplus P₂ P₁)) :
    CEq U (Cmp.iterAt h₁ h₂ s t) (.match_ (t.ssubst s) .stoup (Cmp.iterAt h₁ h₂ .stoup t)) := by
  subst h₁; subst h₂; exact .iter_beta s t

/-- iter-nat at propositionally equal types. -/
theorem CEq.iterAt_nat {S₁ S₂ S₂' : RTy S.Base} {P₁ P₂ P₂' : CTy S.Base} (h₁ : S₁.toC = P₁)
    (h₂ : S₂.toC = P₂) (h₂' : S₂'.toC = P₂') (s : Cmp S Γ Δ P₁)
    (t : Cmp S Γ (some P₁) (.oplus P₂ P₁)) (u : Cmp S Γ (some P₂) P₂') :
    CEq U (u.ssubst (Cmp.iterAt h₁ h₂ s t))
      (Cmp.iterAt h₁ h₂' s (.match_ t (.inl u) (.inr .stoup))) := by
  subst h₁; subst h₂; subst h₂'; exact .iter_nat s t u

/-- iter-codiag at propositionally equal types. -/
theorem CEq.iterAt_codiag {S₁ S₂ : RTy S.Base} {P₁ P₂ : CTy S.Base} (h₁ : S₁.toC = P₁)
    (h₂ : S₂.toC = P₂) (h₂₁ : (RTy.oplus S₂ S₁).toC = .oplus P₂ P₁) (s : Cmp S Γ Δ P₁)
    (t : Cmp S Γ (some P₁) (.oplus (.oplus P₂ P₁) P₁)) :
    CEq U (Cmp.iterAt h₁ h₂ s (Cmp.iterAt h₁ h₂₁ .stoup t))
      (Cmp.iterAt h₁ h₂ s (.match_ t .stoup (.inr .stoup))) := by
  subst h₁; subst h₂; exact .iter_codiag s t

/-- iter-unif at propositionally equal types.  The side condition is on `h` transported to the
returner types. -/
theorem CEq.iterAt_unif {S₁ S₁' S₂ : RTy S.Base} {P₁ P₁' P₂ : CTy S.Base} (h₁ : S₁.toC = P₁)
    (h₁' : S₁'.toC = P₁') (h₂ : S₂.toC = P₂) (s : Cmp S Γ Δ P₁) (h : Cmp S Γ (some P₁) P₁')
    (t : Cmp S Γ (some P₁) (.oplus P₂ P₁)) (t' : Cmp S Γ (some P₁') (.oplus P₂ P₁'))
    (hU : U.ret (S₁ := S₁) (S₁' := S₁') (h.cast rfl (by rw [h₁]) h₁'.symm))
    (hyp : CEq U (.match_ t (.inl .stoup) (.inr h)) (t'.ssubst h)) :
    CEq U (Cmp.iterAt h₁ h₂ s t) (Cmp.iterAt h₁' h₂ (h.ssubst s) t') := by
  subst h₁; subst h₁'; subst h₂; exact .iter_unif s h t t' hU hyp

/-- fix-β at propositionally equal types. -/
theorem CEq.fixAt_beta {L M : LTy S.Base} {P Q : CTy S.Base} (hL : L.toC = P) (hM : M.toC = Q)
    (s : Cmp S Γ Δ P) (t : Cmp S Γ (some (.with_ P Q)) Q) :
    CEq U (Cmp.fixAt hL hM s t) (t.ssubst (.pair s (Cmp.fixAt hL hM s t))) := by
  subst hL; subst hM; exact .fix_beta s t

/-- fix-nat at propositionally equal types. -/
theorem CEq.fixAt_nat {L L' M : LTy S.Base} {P P' Q : CTy S.Base} (hL : L.toC = P)
    (hL' : L'.toC = P') (hM : M.toC = Q) (s : Cmp S Γ Δ P') (u : Cmp S Γ (some P') P)
    (t : Cmp S Γ (some (.with_ P Q)) Q) :
    CEq U (Cmp.fixAt hL hM (u.ssubst s) t)
      (Cmp.fixAt hL' hM s (t.ssubst (.pair (u.ssubst (.fst .stoup)) (.snd .stoup)))) := by
  subst hL; subst hL'; subst hM; exact .fix_nat s u t

/-- fix-diag at propositionally equal types. -/
theorem CEq.fixAt_diag {L M : LTy S.Base} {P Q : CTy S.Base} (hL : L.toC = P) (hM : M.toC = Q)
    (hLM : (LTy.with_ L M).toC = .with_ P Q) (s : Cmp S Γ Δ P)
    (t : Cmp S Γ (some (.with_ (.with_ P Q) Q)) Q) :
    CEq U (Cmp.fixAt hL hM s (Cmp.fixAt hLM hM .stoup t))
      (Cmp.fixAt hL hM s (t.ssubst (.pair .stoup (.snd .stoup)))) := by
  subst hL; subst hM; exact .fix_diag s t

/-- fix-unif at propositionally equal types.  The side condition is on `h` transported to the
label types. -/
theorem CEq.fixAt_unif {L M M' : LTy S.Base} {P Q Q' : CTy S.Base} (hL : L.toC = P)
    (hM : M.toC = Q) (hM' : M'.toC = Q') (s : Cmp S Γ Δ P) (h : Cmp S Γ (some Q') Q)
    (t : Cmp S Γ (some (.with_ P Q)) Q) (t' : Cmp S Γ (some (.with_ P Q')) Q')
    (hU : U.lab (M' := M') (M := M) (h.cast rfl (by rw [hM']) hM.symm))
    (hyp : CEq U (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) (h.ssubst t')) :
    CEq U (Cmp.fixAt hL hM s t) (h.ssubst (Cmp.fixAt hL hM' s t')) := by
  subst hL; subst hM; subst hM'; exact .fix_unif s h t t' hU hyp

end AtEqv

end EEC

end SSA
