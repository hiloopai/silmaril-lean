module

public import Silmaril.SSA.Krishnaswami9BA.Sig.Hom.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Sig/Hom.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

public section

namespace SSA

variable {S S' : Sig}

namespace Ren.Over

variable {h : Sig.Hom S S'} {Γ Δ : Ctx S}

theorem proof_lift {ρ : Ren Γ Δ} {ρ' : Ren (h.ctx Γ) (h.ctx Δ)} (H : Ren.Over h ρ ρ') {A : S.Ty} :
    Ren.Over h (ρ.lift (A := A)) ρ'.lift := by
  intro B x
  cases x with
  | z => rfl
  | s x => exact congrArg Var.s (H x)

theorem proof_swap {A B : S.Ty} : Ren.Over h (Ren.swap (Γ := Γ) (A := A) (B := B)) Ren.swap := by
  intro C x
  match x with
  | .z => rfl
  | .s .z => rfl
  | .s (.s x) => rfl

end Ren.Over

theorem Tm.proof_map_ren (h : Sig.Hom S S') : {ε : Eff} → {Γ Δ : Ctx S} → {A : S.Ty} → (a : Tm S ε Γ A) →
    {ρ : Ren Γ Δ} → {ρ' : Ren (h.ctx Γ) (h.ctx Δ)} → Ren.Over h ρ ρ' →
    (a.ren ρ).map h = (a.map h).ren ρ'
  | _, _, _, _, .var x, _, _, H => congrArg Tm.var (H x).symm
  | _, _, _, _, .pop p a, _, _, H => by
    simp only [Tm.ren, Tm.map, Tm.ren_castTy, Tm.proof_map_ren h a H]
  | _, _, _, _, .eop f a, _, _, H => by
    simp only [Tm.ren, Tm.map, Tm.ren_castTy, Tm.proof_map_ren h a H]
  | _, _, _, _, .let_ a b, _, _, H => by
    simp only [Tm.ren, Tm.map, Tm.proof_map_ren h a H, Tm.proof_map_ren h b H.proof_lift]
  | _, _, _, _, .unit, _, _, _ => rfl
  | _, _, _, _, .pair a b, _, _, H => by
    simp only [Tm.ren, Tm.map, Tm.proof_map_ren h a H, Tm.proof_map_ren h b H]
  | _, _, _, _, .letpair a c, _, _, H => by
    simp only [Tm.ren, Tm.map, Tm.proof_map_ren h a H, Tm.proof_map_ren h c H.proof_lift.proof_lift]
  | _, _, _, _, .inl a, _, _, H => by simp only [Tm.ren, Tm.map, Tm.proof_map_ren h a H]
  | _, _, _, _, .inr a, _, _, H => by simp only [Tm.ren, Tm.map, Tm.proof_map_ren h a H]
  | _, _, _, _, .case a b c, _, _, H => by
    simp only [Tm.ren, Tm.map, Tm.proof_map_ren h a H, Tm.proof_map_ren h b H.proof_lift, Tm.proof_map_ren h c H.proof_lift]
  | _, _, _, _, .abort a, _, _, H => by simp only [Tm.ren, Tm.map, Tm.proof_map_ren h a H]
  | _, _, _, _, .iter a b, _, _, H => by
    simp only [Tm.ren, Tm.map, Tm.proof_map_ren h a H, Tm.proof_map_ren h b H.proof_lift]

theorem Tm.proof_map_wk (h : Sig.Hom S S') {ε : Eff} {Γ : Ctx S} {A B : S.Ty} (a : Tm S ε Γ A) :
    (a.wk (B := B)).map h = (a.map h).wk :=
  Tm.proof_map_ren h a Ren.Over.wk

theorem Tm.proof_map_up (h : Sig.Hom S S') {ε : Eff} : {Γ : Ctx S} → {A : S.Ty} →
    (v : Tm S .pure Γ A) → (v.up (ε := ε)).map h = (v.map h).up
  | _, _, .var x => by simp only [Tm.up, Tm.map]
  | _, _, .pop p a => by simp only [Tm.up, Tm.map, Tm.up_castTy, Tm.proof_map_up h a]
  | _, _, .let_ a b => by simp only [Tm.up, Tm.map, Tm.proof_map_up h a, Tm.proof_map_up h b]
  | _, _, .unit => by simp only [Tm.up, Tm.map]
  | _, _, .pair a b => by simp only [Tm.up, Tm.map, Tm.proof_map_up h a, Tm.proof_map_up h b]
  | _, _, .letpair a c => by simp only [Tm.up, Tm.map, Tm.proof_map_up h a, Tm.proof_map_up h c]
  | _, _, .inl a => by simp only [Tm.up, Tm.map, Tm.proof_map_up h a]
  | _, _, .inr a => by simp only [Tm.up, Tm.map, Tm.proof_map_up h a]
  | _, _, .case a b c => by
    simp only [Tm.up, Tm.map, Tm.proof_map_up h a, Tm.proof_map_up h b, Tm.proof_map_up h c]
  | _, _, .abort a => by simp only [Tm.up, Tm.map, Tm.proof_map_up h a]

namespace Subst.Over

variable {h : Sig.Hom S S'} {Γ Δ : Ctx S}

theorem proof_id : Subst.Over h (Subst.id Γ) (Subst.id (h.ctx Γ)) := fun _ _ => rfl

theorem proof_wk {A : S.Ty} : Subst.Over h (Subst.wk (Γ := Γ) (A := A)) Subst.wk := fun _ _ => rfl

theorem proof_wk₂ {A B : S.Ty} : Subst.Over h (Subst.wk₂ (Γ := Γ) (A := A) (B := B)) Subst.wk₂ :=
  fun _ _ => rfl

theorem proof_cons {σ : Subst Γ Δ} {σ' : Subst (h.ctx Γ) (h.ctx Δ)} (H : Subst.Over h σ σ') {A : S.Ty}
    (v : Tm S .pure Δ A) : Subst.Over h (σ.cons v) (σ'.cons (v.map h)) := by
  intro B x
  cases x with
  | z => rfl
  | s x => exact H x

theorem proof_lift {σ : Subst Γ Δ} {σ' : Subst (h.ctx Γ) (h.ctx Δ)} (H : Subst.Over h σ σ') {A : S.Ty} :
    Subst.Over h (σ.lift (A := A)) σ'.lift := by
  intro B x
  cases x with
  | z => rfl
  | s x =>
    show (σ' (x.map h)).wk = ((σ x).wk).map h
    rw [H x, Tm.proof_map_wk]

theorem proof_pair {A B : S.Ty} :
    Subst.Over h (Subst.pair (Γ := Γ) (A := A) (B := B)) Subst.pair :=
  Subst.Over.proof_wk₂.proof_cons _

end Subst.Over

theorem Tm.proof_map_subst (h : Sig.Hom S S') : {ε : Eff} → {Γ Δ : Ctx S} → {A : S.Ty} →
    (a : Tm S ε Γ A) → {σ : Subst Γ Δ} → {σ' : Subst (h.ctx Γ) (h.ctx Δ)} → Subst.Over h σ σ' →
    (a.subst σ).map h = (a.map h).subst σ'
  | _, _, _, _, .var x, _, _, H => by
    show ((_ : Tm S .pure _ _).up).map h = (_ : Tm S' .pure _ _).up
    rw [Tm.proof_map_up, H x]
  | _, _, _, _, .pop p a, _, _, H => by
    simp only [Tm.subst, Tm.map, Tm.subst_castTy, Tm.proof_map_subst h a H]
  | _, _, _, _, .eop f a, _, _, H => by
    simp only [Tm.subst, Tm.map, Tm.subst_castTy, Tm.proof_map_subst h a H]
  | _, _, _, _, .let_ a b, _, _, H => by
    simp only [Tm.subst, Tm.map, Tm.proof_map_subst h a H, Tm.proof_map_subst h b H.proof_lift]
  | _, _, _, _, .unit, _, _, _ => rfl
  | _, _, _, _, .pair a b, _, _, H => by
    simp only [Tm.subst, Tm.map, Tm.proof_map_subst h a H, Tm.proof_map_subst h b H]
  | _, _, _, _, .letpair a c, _, _, H => by
    simp only [Tm.subst, Tm.map, Tm.proof_map_subst h a H, Tm.proof_map_subst h c H.proof_lift.proof_lift]
  | _, _, _, _, .inl a, _, _, H => by simp only [Tm.subst, Tm.map, Tm.proof_map_subst h a H]
  | _, _, _, _, .inr a, _, _, H => by simp only [Tm.subst, Tm.map, Tm.proof_map_subst h a H]
  | _, _, _, _, .case a b c, _, _, H => by
    simp only [Tm.subst, Tm.map, Tm.proof_map_subst h a H, Tm.proof_map_subst h b H.proof_lift,
      Tm.proof_map_subst h c H.proof_lift]
  | _, _, _, _, .abort a, _, _, H => by simp only [Tm.subst, Tm.map, Tm.proof_map_subst h a H]
  | _, _, _, _, .iter a b, _, _, H => by
    simp only [Tm.subst, Tm.map, Tm.proof_map_subst h a H, Tm.proof_map_subst h b H.proof_lift]

theorem Subst.proof_map_over (h : Sig.Hom S S') : {Γ Δ : Ctx S} → (σ : Subst Γ Δ) →
    Subst.Over h σ (σ.map h)
  | [], _, _ => fun _ x => nomatch x
  | _ :: _, _, σ => fun _ x =>
    match x with
    | .z => rfl
    | .s x => Subst.proof_map_over h (fun _ y => σ (.s y)) x

variable {h : Sig.Hom S S'} {ε : Eff} {Γ : Ctx S} {A B C A' : S.Ty}

theorem Tm.proof_map_subst₁ (b : Tm S ε (A :: Γ) B) (v : Tm S .pure Γ A) :
    (b.subst₁ v).map h = (b.map h).subst₁ (v.map h) :=
  Tm.proof_map_subst h b (Subst.Over.proof_id.proof_cons v)

theorem Tm.proof_map_subst₂ (e : Tm S ε (B :: A :: Γ) C) (v : Tm S .pure Γ A) (w : Tm S .pure Γ B) :
    (e.subst₂ v w).map h = (e.map h).subst₂ (v.map h) (w.map h) :=
  Tm.proof_map_subst h e ((Subst.Over.proof_id.proof_cons v).proof_cons w)

theorem Tm.proof_map_substTop (b : Tm S ε (A' :: Γ) B) (v : Tm S .pure (A :: Γ) A') :
    (b.substTop v).map h = (b.map h).substTop (v.map h) :=
  Tm.proof_map_subst h b (Subst.Over.proof_wk.proof_cons v)

theorem Tm.proof_map_subst_pair (e : Tm S ε (.prod A B :: Γ) C) :
    (e.subst Subst.pair).map h = (e.map h).subst Subst.pair :=
  Tm.proof_map_subst h e Subst.Over.proof_pair

theorem VEqv.proof_castTy {Γ : Ctx S} {A B : S.Ty} (e : A = B) {v v' : Tm S .pure Γ A}
    (hv : VEqv v v') : VEqv (Tm.castTy e v) (Tm.castTy e v') := by
  subst e
  exact hv

theorem VEqv.proof_map (h : Sig.Hom S S') {Γ : Ctx S} {A : S.Ty} {v v' : Tm S .pure Γ A}
    (hv : VEqv v v') : VEqv (v.map h) (v'.map h) := by
  induction hv with
  | refl v => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | pop_congr p _ ih => exact (VEqv.pop_congr _ (ih.proof_castTy _)).proof_castTy _
  | let_congr _ _ ihv ihw => exact .let_congr ihv ihw
  | pair_congr _ _ ihv ihw => exact .pair_congr ihv ihw
  | letpair_congr _ _ ihv ihw => exact .letpair_congr ihv ihw
  | inl_congr _ ih => exact .inl_congr ih
  | inr_congr _ ih => exact .inr_congr ih
  | case_congr _ _ _ ihv ih₁ ih₂ => exact .case_congr ihv ih₁ ih₂
  | abort_congr _ ih => exact .abort_congr ih
  | let_beta v e =>
    simpa only [Tm.map, Tm.proof_map_subst₁] using VEqv.let_beta (v.map h) (e.map h)
  | pair_beta v w e =>
    simpa only [Tm.map, Tm.proof_map_subst₂] using VEqv.pair_beta (v.map h) (w.map h) (e.map h)
  | pair_eta v e =>
    simpa only [Tm.map, Tm.proof_map_subst₁, Tm.proof_map_subst_pair] using
      VEqv.pair_eta (v.map h) (e.map h)
  | case_beta_l v e e' =>
    simpa only [Tm.map, Tm.proof_map_subst₁] using VEqv.case_beta_l (v.map h) (e.map h) (e'.map h)
  | case_beta_r v e e' =>
    simpa only [Tm.map, Tm.proof_map_subst₁] using VEqv.case_beta_r (v.map h) (e.map h) (e'.map h)
  | case_eta v e =>
    simpa only [Tm.map, Tm.proof_map_subst₁, Tm.proof_map_substTop, Var.map] using
      VEqv.case_eta (v.map h) (e.map h)
  | zero_eta v e =>
    simpa only [Tm.map, Tm.proof_map_subst₁] using VEqv.zero_eta (v.map h) (e.map h)
  | unit_eta v => exact .unit_eta _

end SSA
