module

public import Silmaril.SSA.KrishnaswamiCAS.Sig.ThrSigSubst.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Sig/ThrSigSubst.lean
   Revision bed92cca65c5cd18f093585f182c6932944f0ddc. See docs/ssa/ssa-v2/krishnaswami-cas.md. -/

public section

namespace SSA

variable {S : Sig} {E : Type} {src trg : E → SSA.Ty S.Base}

local notation "S'" => Sig.ext S E src trg

namespace Ren.OverL

variable {Γ Δ : Ctx S}

theorem proof_lift {ρ : Ren Γ Δ} {ρ' : Ren (S := S') Γ Δ} (H : Ren.OverL ρ ρ') {A : S.Ty} :
    Ren.OverL (ρ.lift (A := A)) (Ren.lift (S := S') (A := A) ρ') := by
  intro B x
  cases x with
  | z => rfl
  | s x => exact congrArg Var.s (H x)

end Ren.OverL

theorem Tm.proof_lift_ren : {ε : Eff} → {Γ Δ : Ctx S} → {A : S.Ty} → (a : Tm S ε Γ A) →
    {ρ : Ren Γ Δ} → {ρ' : Ren (S := S') Γ Δ} → Ren.OverL ρ ρ' →
    (a.ren ρ).lift (E := E) (src := src) (trg := trg) = a.lift.ren ρ'
  | _, _, _, _, .var x, _, _, H => congrArg Tm.var (H x).symm
  | _, _, _, _, .pop p a, _, _, H => by simp only [Tm.ren, Tm.lift, Tm.proof_lift_ren a H]
  | _, _, _, _, .eop f a, _, _, H => by
    simp only [Tm.ren, Tm.lift, Tm.proof_lift_ren a H]
    rfl
  | _, _, _, _, .let_ a b, _, _, H => by
    simp only [Tm.ren, Tm.lift, Tm.proof_lift_ren a H, Tm.proof_lift_ren b H.proof_lift]
  | _, _, _, _, .unit, _, _, _ => rfl
  | _, _, _, _, .pair a b, _, _, H => by
    simp only [Tm.ren, Tm.lift, Tm.proof_lift_ren a H, Tm.proof_lift_ren b H]
  | _, _, _, _, .letpair a c, _, _, H => by
    simp only [Tm.ren, Tm.lift, Tm.proof_lift_ren a H, Tm.proof_lift_ren c H.proof_lift.proof_lift]
  | _, _, _, _, .inl a, _, _, H => by simp only [Tm.ren, Tm.lift, Tm.proof_lift_ren a H]
  | _, _, _, _, .inr a, _, _, H => by simp only [Tm.ren, Tm.lift, Tm.proof_lift_ren a H]
  | _, _, _, _, .case a b c, _, _, H => by
    simp only [Tm.ren, Tm.lift, Tm.proof_lift_ren a H, Tm.proof_lift_ren b H.proof_lift, Tm.proof_lift_ren c H.proof_lift]
  | _, _, _, _, .abort a, _, _, H => by simp only [Tm.ren, Tm.lift, Tm.proof_lift_ren a H]
  | _, _, _, _, .iter a b, _, _, H => by
    simp only [Tm.ren, Tm.lift, Tm.proof_lift_ren a H, Tm.proof_lift_ren b H.proof_lift]

theorem Tm.proof_lift_wk {ε : Eff} {Γ : Ctx S} {A B : S.Ty} (a : Tm S ε Γ A) :
    (a.wk (B := B)).lift (E := E) (src := src) (trg := trg) = Tm.wk (S := S') (B := B) a.lift :=
  Tm.proof_lift_ren a Ren.OverL.wk

theorem Tm.proof_lift_up {ε : Eff} : {Γ : Ctx S} → {A : S.Ty} → (v : Tm S .pure Γ A) →
    (v.up (ε := ε)).lift (E := E) (src := src) (trg := trg) = v.lift.up
  | _, _, .var x => by simp only [Tm.up, Tm.lift]
  | _, _, .pop p a => by simp only [Tm.up, Tm.lift, Tm.proof_lift_up a]
  | _, _, .let_ a b => by simp only [Tm.up, Tm.lift, Tm.proof_lift_up a, Tm.proof_lift_up b]
  | _, _, .unit => by simp only [Tm.up, Tm.lift]
  | _, _, .pair a b => by simp only [Tm.up, Tm.lift, Tm.proof_lift_up a, Tm.proof_lift_up b]
  | _, _, .letpair a c => by simp only [Tm.up, Tm.lift, Tm.proof_lift_up a, Tm.proof_lift_up c]
  | _, _, .inl a => by simp only [Tm.up, Tm.lift, Tm.proof_lift_up a]
  | _, _, .inr a => by simp only [Tm.up, Tm.lift, Tm.proof_lift_up a]
  | _, _, .case a b c => by simp only [Tm.up, Tm.lift, Tm.proof_lift_up a, Tm.proof_lift_up b, Tm.proof_lift_up c]
  | _, _, .abort a => by simp only [Tm.up, Tm.lift, Tm.proof_lift_up a]

namespace Subst.OverL

variable {Γ Δ : Ctx S}

theorem proof_id : Subst.OverL (E := E) (src := src) (trg := trg) (Subst.id Γ) (Subst.id (S := S') Γ) :=
  fun _ _ => rfl

theorem proof_wk {A : S.Ty} : Subst.OverL (E := E) (src := src) (trg := trg)
    (Subst.wk (Γ := Γ) (A := A)) (Subst.wk (S := S')) := fun _ _ => rfl

theorem proof_wk₂ {A B : S.Ty} : Subst.OverL (E := E) (src := src) (trg := trg)
    (Subst.wk₂ (Γ := Γ) (A := A) (B := B)) (Subst.wk₂ (S := S')) := fun _ _ => rfl

theorem proof_cons {σ : Subst Γ Δ} {σ' : Subst (S := S') Γ Δ} (H : Subst.OverL σ σ') {A : S.Ty}
    (v : Tm S .pure Δ A) : Subst.OverL (σ.cons v) (Subst.cons (S := S') σ' v.lift) := by
  intro B x
  cases x with
  | z => rfl
  | s x => exact H x

theorem proof_lift {σ : Subst Γ Δ} {σ' : Subst (S := S') Γ Δ} (H : Subst.OverL σ σ') {A : S.Ty} :
    Subst.OverL (σ.lift (A := A)) (Subst.lift (S := S') (A := A) σ') := by
  intro B x
  cases x with
  | z => rfl
  | s x =>
    show Tm.wk (S := S') (σ' x.lift) = ((σ x).wk).lift
    rw [H x, Tm.proof_lift_wk]

theorem proof_pair {A B : S.Ty} : Subst.OverL (E := E) (src := src) (trg := trg)
    (Subst.pair (Γ := Γ) (A := A) (B := B)) (Subst.pair (S := S')) :=
  Subst.OverL.proof_wk₂.proof_cons _

end Subst.OverL

theorem Tm.proof_lift_subst : {ε : Eff} → {Γ Δ : Ctx S} → {A : S.Ty} → (a : Tm S ε Γ A) →
    {σ : Subst Γ Δ} → {σ' : Subst (S := S') Γ Δ} → Subst.OverL σ σ' →
    (a.subst σ).lift (E := E) (src := src) (trg := trg) = a.lift.subst σ'
  | _, _, _, _, .var x, _, _, H => by
    show ((_ : Tm S .pure _ _).up).lift = (_ : Tm S' .pure _ _).up
    rw [Tm.proof_lift_up, H x]
  | _, _, _, _, .pop p a, _, _, H => by simp only [Tm.subst, Tm.lift, Tm.proof_lift_subst a H]
  | _, _, _, _, .eop f a, _, _, H => by
    simp only [Tm.subst, Tm.lift, Tm.proof_lift_subst a H]
    rfl
  | _, _, _, _, .let_ a b, _, _, H => by
    simp only [Tm.subst, Tm.lift, Tm.proof_lift_subst a H, Tm.proof_lift_subst b H.proof_lift]
  | _, _, _, _, .unit, _, _, _ => rfl
  | _, _, _, _, .pair a b, _, _, H => by
    simp only [Tm.subst, Tm.lift, Tm.proof_lift_subst a H, Tm.proof_lift_subst b H]
  | _, _, _, _, .letpair a c, _, _, H => by
    simp only [Tm.subst, Tm.lift, Tm.proof_lift_subst a H, Tm.proof_lift_subst c H.proof_lift.proof_lift]
  | _, _, _, _, .inl a, _, _, H => by simp only [Tm.subst, Tm.lift, Tm.proof_lift_subst a H]
  | _, _, _, _, .inr a, _, _, H => by simp only [Tm.subst, Tm.lift, Tm.proof_lift_subst a H]
  | _, _, _, _, .case a b c, _, _, H => by
    simp only [Tm.subst, Tm.lift, Tm.proof_lift_subst a H, Tm.proof_lift_subst b H.proof_lift,
      Tm.proof_lift_subst c H.proof_lift]
  | _, _, _, _, .abort a, _, _, H => by simp only [Tm.subst, Tm.lift, Tm.proof_lift_subst a H]
  | _, _, _, _, .iter a b, _, _, H => by
    simp only [Tm.subst, Tm.lift, Tm.proof_lift_subst a H, Tm.proof_lift_subst b H.proof_lift]

variable {ε : Eff} {Γ : Ctx S} {A B C A' : S.Ty}

theorem Tm.proof_lift_subst₁ (b : Tm S ε (A :: Γ) B) (v : Tm S .pure Γ A) :
    (b.subst₁ v).lift (E := E) (src := src) (trg := trg) = Tm.subst₁ (S := S') b.lift v.lift :=
  Tm.proof_lift_subst b (Subst.OverL.proof_id.proof_cons v)

theorem Tm.proof_lift_subst₂ (e : Tm S ε (B :: A :: Γ) C) (v : Tm S .pure Γ A) (w : Tm S .pure Γ B) :
    (e.subst₂ v w).lift (E := E) (src := src) (trg := trg) =
      Tm.subst₂ (S := S') e.lift v.lift w.lift :=
  Tm.proof_lift_subst e ((Subst.OverL.proof_id.proof_cons v).proof_cons w)

theorem Tm.proof_lift_substTop (b : Tm S ε (A' :: Γ) B) (v : Tm S .pure (A :: Γ) A') :
    (b.substTop v).lift (E := E) (src := src) (trg := trg) =
      Tm.substTop (S := S') b.lift v.lift :=
  Tm.proof_lift_subst b (Subst.OverL.proof_wk.proof_cons v)

theorem Tm.proof_lift_subst_pair (e : Tm S ε (.prod A B :: Γ) C) :
    (e.subst Subst.pair).lift (E := E) (src := src) (trg := trg) =
      Tm.subst (S := S') Subst.pair e.lift :=
  Tm.proof_lift_subst e Subst.OverL.proof_pair

theorem VEqv.proof_lift {Γ : Ctx S} {A : S.Ty} {v v' : Tm S .pure Γ A} (hv : VEqv v v') :
    VEqv (v.lift (E := E) (src := src) (trg := trg)) v'.lift := by
  induction hv with
  | refl v => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | pop_congr p _ ih => exact VEqv.pop_congr (S := S') p ih
  | let_congr _ _ ihv ihw => exact .let_congr ihv ihw
  | pair_congr _ _ ihv ihw => exact .pair_congr ihv ihw
  | letpair_congr _ _ ihv ihw => exact .letpair_congr ihv ihw
  | inl_congr _ ih => exact .inl_congr ih
  | inr_congr _ ih => exact .inr_congr ih
  | case_congr _ _ _ ihv ih₁ ih₂ => exact .case_congr ihv ih₁ ih₂
  | abort_congr _ ih => exact .abort_congr ih
  | let_beta v e =>
    simpa only [Tm.lift, Tm.proof_lift_subst₁] using VEqv.let_beta (S := S') v.lift e.lift
  | pair_beta v w e =>
    simpa only [Tm.lift, Tm.proof_lift_subst₂] using VEqv.pair_beta (S := S') v.lift w.lift e.lift
  | pair_eta v e =>
    simpa only [Tm.lift, Tm.proof_lift_subst₁, Tm.proof_lift_subst_pair] using
      VEqv.pair_eta (S := S') v.lift e.lift
  | case_beta_l v e e' =>
    simpa only [Tm.lift, Tm.proof_lift_subst₁] using
      VEqv.case_beta_l (S := S') v.lift e.lift e'.lift
  | case_beta_r v e e' =>
    simpa only [Tm.lift, Tm.proof_lift_subst₁] using
      VEqv.case_beta_r (S := S') v.lift e.lift e'.lift
  | case_eta v e =>
    simpa only [Tm.lift, Tm.proof_lift_subst₁, Tm.proof_lift_substTop, Var.lift] using
      VEqv.case_eta (S := S') v.lift e.lift
  | zero_eta v e =>
    simpa only [Tm.lift, Tm.proof_lift_subst₁] using VEqv.zero_eta (S := S') v.lift e.lift
  | unit_eta v => exact .unit_eta _

end SSA
