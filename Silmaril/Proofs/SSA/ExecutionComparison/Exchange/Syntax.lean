module

public import Silmaril.SSA.ExecutionComparison.Exchange.Defs

public section

namespace SSA.ExecutionComparison.Exchange.Proofs

open Nom Ref PrimitiveExchange
variable {Γ Δ : Ctx sig} {l k : sig.LTy} {p : sig.CTy} {A : sig.Ty}

theorem var_eq (x : Var Γ A) (γ : I.env Γ) : I.var x γ = model.var x γ := by
  induction x <;> simp only [Model.var, *]

theorem val_eq : {Γ : Ctx sig} → {A : sig.Ty} → (v : Tm sig .pure Γ A) →
    (γ : I.env Γ) → I.val v γ = model.val v γ
  | _, _, .var x, γ => by simp only [Model.val, var_eq]
  | _, _, .pop p _, _ => nomatch p
  | _, _, .let_ v u, γ => by simp only [Model.val]; rw [val_eq v γ, val_eq u]
  | _, _, .unit, _ => rfl
  | _, _, .pair v u, γ => by simp only [Model.val]; rw [val_eq v γ, val_eq u γ]
  | _, _, .letpair v u, γ => by simp only [Model.val]; rw [val_eq v γ, val_eq u]
  | _, _, .inl v, γ => by simp only [Model.val]; rw [val_eq v γ]
  | _, _, .inr v, γ => by simp only [Model.val]; rw [val_eq v γ]
  | _, _, .case v u w, γ => by
    simp only [Model.val]
    rw [val_eq v γ]
    cases model.val v γ with
    | inl a => exact val_eq u (γ, a)
    | inr b => exact val_eq w (γ, b)
  | _, _, .abort v, γ => (I.val v γ).elim
termination_by _ _ v _ => sizeOf v
decreasing_by all_goals (first | erw [Tm.let_.sizeOf_spec] | erw [Tm.pair.sizeOf_spec] | erw [Tm.letpair.sizeOf_spec] | erw [Tm.inl.sizeOf_spec] | erw [Tm.inr.sizeOf_spec] | erw [Tm.case.sizeOf_spec]); omega

theorem ren_eq (ρ : Ren Γ Δ) : I.renEnv ρ = model.renEnv ρ := by
  funext δ
  induction Γ <;> simp only [Model.renEnv, var_eq, *]
  case cons ih => exact congrArg (fun x => (x,_)) (ih _)

theorem subst_eq (σ : Subst Γ Δ) : I.substEnv σ = model.substEnv σ := by
  funext δ
  induction Γ <;> simp only [Model.substEnv, val_eq, *]
  case cons ih => exact congrArg (fun x => (x,_)) (ih _)

theorem pred_ren (P : Assn I Γ) (ρ : Ren Γ Δ) : pred (P.ren ρ) = (pred P).ren ρ := by
  simp only [pred, Assn.ren, Assn.map, ren_eq]

theorem pred_subst (P : Assn I Γ) (σ : Subst Γ Δ) :
    pred (P.substS σ) = (pred P).substS σ := by
  simp only [pred, Assn.substS, Assn.map, subst_eq]

theorem pred_eqTop (v : Tm sig .pure Γ A) :
    pred (Assn.eqTop v) = Assn.eqTop v := by
  simp only [pred, Assn.eqTop, Assn.pure, val_eq]

theorem pred_inlTop {B : sig.Ty} (v : Tm sig .pure Γ (.sum A B)) :
    pred (Assn.inlTop v) = Assn.inlTop v := by
  simp only [pred, Assn.inlTop, Assn.pure, val_eq]

theorem pred_inrTop {B : sig.Ty} (v : Tm sig .pure Γ (.sum A B)) :
    pred (Assn.inrTop v) = Assn.inrTop v := by
  simp only [pred, Assn.inrTop, Assn.pure, val_eq]

theorem pred_pairTop {B : sig.Ty} (v : Tm sig .pure Γ (.prod A B)) :
    pred (Assn.pairTop v) = Assn.pairTop v := by
  simp only [pred, Assn.pairTop, Assn.pure, val_eq]

theorem pred_preAt {f : Op} (v : Tm sig .pure Γ (sig.esrc f)) (e : Tm sig .pure Γ (spec f).G) :
    pred ((shared.sp f).preAt v e) = (target.sp f).preAt v e := by
  simp only [pred, Spec.preAt, val_eq]
  rfl

theorem pred_postAt {f : Op} (v : Tm sig .pure Γ (sig.esrc f)) (e : Tm sig .pure Γ (spec f).G) :
    pred ((shared.sp f).postAt v e) = (target.sp f).postAt v e := by
  simp only [pred, Spec.postAt, val_eq]
  rfl

theorem pred_apply (P : Assn I (A :: Γ)) (v : Tm sig .pure Γ A) :
    pred (P.subst v) = (pred P).subst v := by
  simp only [pred, Assn.subst, val_eq]

theorem pred_and (P Q : Assn I Γ) : pred (P.and Q) = (pred P).and (pred Q) := rfl

theorem pred_star (P Q : Assn I Γ) : pred (P.star Q) = (pred P).star (pred Q) := rfl

theorem pred_or (P Q : Assn I Γ) : pred (P.or Q) = (pred P).or (pred Q) := rfl

theorem pred_wk (P : Assn I Γ) : pred (P.wk (A := A)) = (pred P).wk := rfl

theorem pred_ex (P : Assn I (A :: Γ)) : pred P.ex = (pred P).ex := rfl

theorem term_ren (t : RTm I Γ l p) (ρ : Ren Γ Δ) :
    term (t.ren ρ) = (term t).ren ρ := by
  induction t generalizing Δ <;> simp only [term, RTm.ren, pred_ren, *]
  rfl

theorem term_subst (t : RTm I Γ l p) (σ : Subst Γ Δ) :
    term (t.subst σ) = (term t).subst σ := by
  induction t generalizing Δ <;> simp only [term, RTm.subst, pred_subst, *]
  rfl

theorem term_ssubst (t : RTm I Γ l p) (u : RTm I Γ k (.lab l)) :
    term (t.ssubst u) = (term t).ssubst (term u) := by
  induction t generalizing k <;> simp only [term, RTm.ssubst, RTm.wk, term_ren, *]
  rfl

theorem labels_meet (L K : LTyR I Γ l) : labels (L.meet K) = (labels L).meet (labels K) := by
  induction L <;> cases K <;> simp only [labels, LTyR.meet, *]
  rfl

theorem labels_ex (L : LTyR I (A :: Γ) l) : labels L.ex = (labels L).ex := by
  induction L <;> simp only [labels, LTyR.ex, *]
  rfl

theorem labels_lower (L : LTyR I (A :: Γ) l) (ρ : I.ty A → I.ty A → Prop)
    (h : ∀ (π : FinPerm ℕ) m n, ρ m n → ρ (π • m) (π • n)) :
    labels (L.lower ρ h) = LTyR.lower (I := model) ρ h (labels L) := by
  induction L <;> simp only [labels, LTyR.lower, *]
  rfl

theorem labels_star (L : LTyR I Γ l) (a : Assn I Γ) :
    labels (L.star a) = (labels L).star (pred a) := by
  induction L <;> simp only [labels, LTyR.star, *]
  rfl

theorem labels_and (L : LTyR I Γ l) (a : Assn I Γ) :
    labels (L.and a) = (labels L).and (pred a) := by
  induction L <;> simp only [labels, LTyR.and, *]
  rfl

theorem labels_seq (L : LTyR I Γ l) (a : Fx) :
    labels (L.seq a) = (labels L).seq a := by
  induction L <;> simp only [labels, LTyR.seq, *]

theorem labels_set (L : LTyR I Γ l) (a : Fx) :
    labels (L.set a) = (labels L).set a := by
  induction L <;> simp only [labels, LTyR.set, *]

theorem labels_map (L : LTyR I Γ l) (f : I.env Δ → I.env Γ)
    (h : ∀ (π : FinPerm ℕ) δ, f (π • δ) = π • f δ) :
    labels (L.map f h) = LTyR.map (I := model) f h (labels L) := by
  induction L <;> simp only [labels, LTyR.map, *]
  rfl

theorem labels_wk (L : LTyR I Γ l) : labels (L.wk (A := A)) = (labels L).wk :=
  labels_map L _ _

theorem labels_subst (L : LTyR I Γ l) (σ : Subst Γ Δ) :
    labels (L.substS σ) = (labels L).substS σ := by
  simp only [LTyR.substS, labels_map, subst_eq]

theorem sub {L K : LTyR I Γ l} (h : SubD L K) : SubD (labels L) (labels K) := by
  induction h <;> constructor <;> assumption

theorem eqSet {L K : LTyR I Γ l} (h : L.set Fx.none = K.set Fx.none) :
    (labels L).set Fx.none = (labels K).set Fx.none := by
  rw [← labels_set, ← labels_set, h]

end SSA.ExecutionComparison.Exchange.Proofs
