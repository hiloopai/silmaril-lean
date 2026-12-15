module

public import Silmaril.SSA.Krishnaswami.Trans.CPS.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Trans/CPS.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

variable {S : Sig}

open EEC (ofTy ofCtx ofLTy ofCTy VEq CEq Side)

namespace EEC

@[local simp]
theorem proof_dv_ofCtx : (Γ : SSA.Ctx S) → Ctx.dv (ofCtx Γ) = ofCtx Γ
  | [] => rfl
  | A :: Γ => by
    show (ofTy A).dv :: Ctx.dv (ofCtx Γ) = ofTy A :: ofCtx Γ
    rw [dv_ofTy, proof_dv_ofCtx Γ]

theorem Val.proof_popAt_heq {Γ Γ' : Ctx S} (p : S.POp) {A B : VTy S.Base} (hΓ : Γ = Γ')
    (hA : ofTy (S.psrc p) = A) (hB : ofTy (S.ptrg p) = B) {v : Val S Γ A}
    {v' : Val S Γ' (ofTy (S.psrc p))} (hv : HEq v v') :
    HEq (Val.popAt p hA hB v) (Val.pop p v') := by
  subst hΓ; subst hA; subst hB; cases hv; rfl

theorem Cmp.proof_oplAt_heq {Γ Γ' : Ctx S} {Δ Δ' : Stoup S} (f : S.EOp) {A B : VTy S.Base}
    (hΓ : Γ = Γ') (hΔ : Δ = Δ') (hA : ofTy (S.esrc f) = A) (hB : ofTy (S.etrg f) = B)
    {v : Val S Γ A} {v' : Val S Γ' (ofTy (S.esrc f))} {t : Cmp S Γ Δ (.arr B .ans)}
    {t' : Cmp S Γ' Δ' (.arr (ofTy (S.etrg f)) .ans)} (hv : HEq v v') (ht : HEq t t') :
    HEq (Cmp.oplAt f hA hB v t) (Cmp.opl f v' t') := by
  subst hΓ; subst hΔ; subst hA; subst hB; cases hv; cases ht; rfl

theorem Cmp.proof_fixAt_heq {Γ Γ' : Ctx S} {Δ Δ' : Stoup S} {L L' M M' : LTy S.Base}
    {P Q : CTy S.Base} (hΓ : Γ = Γ') (hΔ : Δ = Δ') (eL : L = L') (eM : M = M')
    (hL : L.toC = P) (hM : M.toC = Q) {s : Cmp S Γ Δ P} {s' : Cmp S Γ' Δ' L'.toC}
    {t : Cmp S Γ (some (.with_ P Q)) Q} {t' : Cmp S Γ' (some (.with_ L'.toC M'.toC)) M'.toC}
    (hs : HEq s s') (ht : HEq t t') :
    HEq (Cmp.fixAt hL hM s t) (Cmp.fix s' t') := by
  subst hΓ; subst hΔ; subst eL; subst eM; subst hL; subst hM; cases hs; cases ht; rfl

end EEC

theorem Var.proof_emb_dv_heq : {Γ : Ctx S} → {A : S.Ty} → (x : Var Γ A) → HEq x.emb.dv x.emb
  | _ :: Γ, _, .z => EEC.Var.z_heq (EEC.proof_dv_ofCtx Γ) (EEC.dv_ofTy _)
  | _ :: Γ, _, .s x =>
    EEC.Var.s_heq (EEC.proof_dv_ofCtx Γ) (EEC.dv_ofTy _) (EEC.dv_ofTy _) (Var.proof_emb_dv_heq x)

theorem Ren.proof_emb_comp_eq {Γ Δ Θ : Ctx S} (ρ : Ren Γ Δ) (ρ' : Ren Δ Θ) :
    (ρ.comp ρ').emb = ρ.emb.comp ρ'.emb := by
  funext B y; exact Ren.emb_comp ρ ρ' y

namespace Tm

theorem proof_toValAux_dv_heq {ε : Eff} {Γ : Ctx S} {A : S.Ty} (v : Tm S ε Γ A) (h : ε = .pure) :
    HEq (v.toValAux h).dv (v.toValAux h) := by
  induction v with
  | var x =>
    simp only [toValAux, EEC.Val.dv_var]
    congr 1
    · exact EEC.proof_dv_ofCtx _
    · exact EEC.dv_ofTy _
    · exact Var.proof_emb_dv_heq x
  | pop p v ih =>
    simp only [toValAux, EEC.Val.dv_pop]
    exact EEC.Val.proof_popAt_heq p (EEC.proof_dv_ofCtx _) _ _ (ih h)
  | eop f a => cases h
  | let_ v w ihv ihw =>
    simp only [toValAux, EEC.Val.dv_let]
    have := ihv h
    have := ihw h
    congr 1 <;> first | exact EEC.proof_dv_ofCtx _ | exact EEC.dv_ofTy _
  | unit =>
    simp only [toValAux, EEC.Val.dv_unit]
    congr 1
    exact EEC.proof_dv_ofCtx _
  | pair v w ihv ihw =>
    simp only [toValAux, EEC.Val.dv_pair]
    have := ihv h
    have := ihw h
    congr 1 <;> first | exact EEC.proof_dv_ofCtx _ | exact EEC.dv_ofTy _
  | letpair v w ihv ihw =>
    simp only [toValAux, EEC.Val.dv_letpair]
    have := ihv h
    have := ihw h
    congr 1 <;> first | exact EEC.proof_dv_ofCtx _ | exact EEC.dv_ofTy _
  | inl v ih =>
    simp only [toValAux, EEC.Val.dv_inl]
    have := ih h
    congr 1 <;> first | exact EEC.proof_dv_ofCtx _ | exact EEC.dv_ofTy _
  | inr v ih =>
    simp only [toValAux, EEC.Val.dv_inr]
    have := ih h
    congr 1 <;> first | exact EEC.proof_dv_ofCtx _ | exact EEC.dv_ofTy _
  | case v w₁ w₂ ihv ih₁ ih₂ =>
    simp only [toValAux, EEC.Val.dv_case]
    have := ihv h
    have := ih₁ h
    have := ih₂ h
    congr 1 <;> first | exact EEC.proof_dv_ofCtx _ | exact EEC.dv_ofTy _
  | abort v ih =>
    simp only [toValAux, EEC.Val.dv_abort]
    have := ih h
    congr 1 <;> first | exact EEC.proof_dv_ofCtx _ | exact EEC.dv_ofTy _
  | iter a b => cases h

/-- One step of a proof that two terms built in the same way over `(ofCtx Γ)ᵛ` and over
`ofCtx Γ` are heterogeneously equal. -/
local macro "heq_step" : tactic =>
  `(tactic| first
    | assumption
    | exact EEC.proof_dv_ofCtx _
    | exact EEC.dv_ofTy _
    | exact Var.proof_emb_dv_heq _
    | (simp only [EEC.CTy.dc, EEC.VTy.dv, EEC.Ctx.dv, EEC.RTy.dl, EEC.dv_ofTy, EEC.proof_dv_ofCtx]
       first | done | rfl)
    | with_reducible apply EEC.Val.proof_popAt_heq
    | with_reducible apply EEC.Cmp.proof_oplAt_heq
    | with_reducible apply EEC.Cmp.proof_fixAt_heq
    | congr 1)

/-- Repeat `heq_step`, a bounded number of times. -/
local macro "heq_steps" : tactic => `(tactic| iterate 24 (try any_goals heq_step))

theorem proof_E_dc_heq {ε : Eff} {Γ : Ctx S} {A : S.Ty} (a : Tm S ε Γ A) : HEq a.E.dc a.Ec := by
  induction a with
  | var x =>
    simp only [E, Ec, EEC.Cmp.dc_ret, EEC.Val.dv_var]
    heq_steps
  | pop p a ih =>
    simp only [E, Ec, EEC.Cmp.dc_ret, EEC.Cmp.dc_letF, EEC.Val.dv_var, EEC.Val.dv_pop,
      EEC.Var.dv_z]
    heq_steps
  | eop f a ih =>
    simp only [E, Ec, EEC.Cmp.dc_letF, EEC.Val.dv_var, EEC.Cmp.dc_opd, EEC.Var.dv_z]
    heq_steps
  | let_ a b iha ihb =>
    simp only [E, Ec, EEC.Cmp.dc_letF]
    heq_steps
  | unit =>
    simp only [E, Ec, EEC.Cmp.dc_ret, EEC.Val.dv_unit]
    heq_steps
  | pair a b iha ihb =>
    simp only [E, Ec, EEC.Cmp.dc_ret, EEC.Cmp.dc_letF, EEC.Val.dv_var, EEC.Val.dv_pair,
      EEC.Var.dv_z, EEC.Var.dv_s, EEC.Cmp.dc_wk]
    heq_steps
  | letpair a c iha ihc =>
    simp only [E, Ec, EEC.Cmp.dc_letF, EEC.Val.dv_var, EEC.Cmp.dc_letpair, EEC.Var.dv_z,
      EEC.Cmp.dc_ren, EEC.Ren.dv_lift, EEC.Ren.dv_wk]
    heq_steps
  | inl a ih =>
    simp only [E, Ec, EEC.Cmp.dc_ret, EEC.Cmp.dc_letF, EEC.Val.dv_var, EEC.Val.dv_inl,
      EEC.Var.dv_z]
    heq_steps
  | inr a ih =>
    simp only [E, Ec, EEC.Cmp.dc_ret, EEC.Cmp.dc_letF, EEC.Val.dv_var, EEC.Val.dv_inr,
      EEC.Var.dv_z]
    heq_steps
  | case a b c iha ihb ihc =>
    simp only [E, Ec, EEC.Cmp.dc_letF, EEC.Val.dv_var, EEC.Cmp.dc_case, EEC.Var.dv_z,
      EEC.Cmp.dc_wk₁]
    heq_steps
  | abort a ih =>
    simp only [E, Ec, EEC.Cmp.dc_letF, EEC.Val.dv_var, EEC.Cmp.dc_abort, EEC.Var.dv_z]
    heq_steps
  | iter a b iha ihb =>
    simp only [E, Ec, iterBody, EEC.Cmp.dc_iter, EEC.Cmp.dc_ret, EEC.Cmp.dc_letF,
      EEC.Cmp.dc_stoup, EEC.Cmp.stoup_ssubst, EEC.Cmp.dc_case, EEC.Cmp.dc_inl, EEC.Cmp.dc_inr,
      EEC.Val.dv_var, EEC.Var.dv_z, EEC.Cmp.ssubst]
    heq_steps

/-- Unfold `C`, `Ec` and the embedding of λ_lab on the term formers, push the renaming and the
substitution for the stoup inside, and compose the renamings. -/
local macro "cps_simp" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [Tm.Cren, Tm.Ec, LTm.toCmp_app, LTm.toCmp_lam, LTm.toCmp_let, LTm.toCmp_op,
    LTm.toCmp_letpair, LTm.toCmp_case, LTm.toCmp_abort, LTm.toCmp_slet, LTm.toCmp_fix,
    LTm.toCmp_fst, LTm.toCmp_snd, LTm.toCmp_stoup, LTm.toCmp_ren, LTm.toCmp_subst, Tm.toVal_var,
    Tm.toVal_pop, Tm.toVal_pair, Tm.toVal_inl, Tm.toVal_inr, Tm.toVal_unit, Var.emb_z, Var.emb_s,
    Subst.emb_cons, Subst.emb_id, Ren.emb_lift, Ren.emb_wk, Ren.proof_emb_comp_eq, Ren.emb_var,
    EEC.Cmp.ssubst_ren, EEC.Cmp.ssubst_ssubst, EEC.Cmp.ren, EEC.Val.ren, EEC.Cmp.ssubst,
    EEC.Ren.lift_z, EEC.Ren.lift_s, EEC.Ren.wk_apply, EEC.Cmp.ren_ren, EEC.Cmp.stoup_ssubst]
    $[$loc]?)

theorem proof_Cren_toCmp (U : Side S) : ∀ {ε : Eff} {Γ Δ : Ctx S} {A : S.Ty} {L : S.LTy}
    (a : Tm S ε Γ A) (ρ : Ren Γ Δ) (r : Reg S (A :: Δ) L),
    CEq U (a.Cren ρ r).toCmp ((a.Ec.ren ρ.emb).ssubst (.lam r.toCmp))
  -- `(λx'. r)(x) = r[x/x']`
  | _, _, _, _, _, .var x, ρ, r => by
    cps_simp
    exact (CEq.arr_beta _ _).symm
  -- `Ec⟦a₁⟧[λx. (λy. r)(p x)/k]`, and `(λy. r)(p x) = let y = p x; r` by ⇒-β and let-β
  | _, _, _, _, _, .pop p a, ρ, r => by
    have iha := proof_Cren_toCmp U a ρ (.let_ (.pop p (.var .z)) r.wk₁)
    cps_simp at iha ⊢
    exact iha.trans (CEq.ssubst_right _
      (.lam_congr ((CEq.let_beta _ _).trans (CEq.arr_beta _ _).symm)))
  -- `Ec⟦a₁⟧[λx. f(x; λy. r)/k]`, and `f(x; λy. r)` is the image of `let y = f(x); r`
  | _, _, _, _, _, .eop f a, ρ, r => by
    have iha := proof_Cren_toCmp U a ρ (.op f (.var .z) r.wk₁)
    cps_simp at iha ⊢
    exact iha
  -- `Ec⟦a₁⟧[λx. Ec⟦b⟧[λy. r/k]/k] = Ec⟦a₁⟧[λx. C⟦b⟧(y. r)/k]`
  | _, _, _, _, _, .let_ a b, ρ, r => by
    have iha := proof_Cren_toCmp U a ρ (Cren b ρ.lift r.wk₁)
    have ihb := proof_Cren_toCmp U b ρ.lift r.wk₁
    cps_simp at iha ihb ⊢
    exact iha.trans (CEq.ssubst_right _ (.lam_congr ihb))
  -- `(λx'. r)(()) = r[()/x']`
  | _, _, _, _, _, .unit, ρ, r => by
    cps_simp
    exact (CEq.arr_beta _ _).symm
  -- `Ec⟦a₁⟧[λx. Ec⟦b⟧[λy. (λz. r)((x, y))/k]/k]`, and `(λz. r)((x, y)) = let z = (x, y); r`
  | _, _, Δ, _, _, .pair (A := A₁) a b, ρ, r => by
    have iha := proof_Cren_toCmp U a ρ (Cren b (ρ.comp (Ren.wk (A := A₁)))
        (.let_ (.pair (.var (.s .z)) (.var .z)) (r.ren (Ren.wk.comp Ren.wk).lift)))
    have ihb := proof_Cren_toCmp U b (ρ.comp (Ren.wk (A := A₁)))
        (.let_ (.pair (.var (.s .z)) (.var .z)) (r.ren (Ren.wk.comp Ren.wk).lift))
    cps_simp at iha ihb ⊢
    simp only [← EEC.Ren.lift_comp] at ihb ⊢
    exact iha.trans (CEq.ssubst_right _ (.lam_congr (ihb.trans (CEq.ssubst_right _
      (.lam_congr ((CEq.let_beta _ _).trans (CEq.arr_beta _ _).symm))))))
  -- `Ec⟦a₁⟧[λw. let (x, y) = w; Ec⟦b⟧[λz. r/k]/k]`
  | _, _, Δ, _, _, .letpair (A := A₁) (B := B₁) a b, ρ, r => by
    have iha := proof_Cren_toCmp U a ρ (.letpair (.var .z)
        (Cren b (ρ.comp (Ren.wk (A := .prod A₁ B₁))).lift.lift
          (r.ren ((Ren.wk.comp Ren.wk).comp Ren.wk).lift)))
    have ihb := proof_Cren_toCmp U b (ρ.comp (Ren.wk (A := .prod A₁ B₁))).lift.lift
      (r.ren ((Ren.wk.comp Ren.wk).comp Ren.wk).lift)
    cps_simp at iha ihb ⊢
    simp only [← EEC.Ren.lift_comp] at ihb ⊢
    exact iha.trans (CEq.ssubst_right _ (.lam_congr (.letpair_congr (.refl _) ihb)))
  -- `ιl`, `ιr`: as for `p a₁`
  | _, _, _, _, _, .inl a, ρ, r => by
    have iha := proof_Cren_toCmp U a ρ (.let_ (.inl (.var .z)) r.wk₁)
    cps_simp at iha ⊢
    exact iha.trans (CEq.ssubst_right _
      (.lam_congr ((CEq.let_beta _ _).trans (CEq.arr_beta _ _).symm)))
  | _, _, _, _, _, .inr a, ρ, r => by
    have iha := proof_Cren_toCmp U a ρ (.let_ (.inr (.var .z)) r.wk₁)
    cps_simp at iha ⊢
    exact iha.trans (CEq.ssubst_right _
      (.lam_congr ((CEq.let_beta _ _).trans (CEq.arr_beta _ _).symm)))
  -- `Ec⟦a₁⟧[λw. case w {ιl x. Ec⟦b⟧[λz. r/k]; ιr y. Ec⟦c⟧[λz. r/k]}/k]`; the clause of `C` has
  -- the join point `let k = λz. r` and the branches `C⟦b⟧(z. k(z))`, `C⟦c⟧(z. k(z))`
  | _, _, Δ, _, L, .case (A := A₁) (B := B₁) (C := C) a b c, ρ, r => by
    have iha := proof_Cren_toCmp U a ρ (.slet (.lam r.wk₁)
        (.case (.var .z) (Cren b (ρ.comp (Ren.wk (A := .sum A₁ B₁))).lift (.app .stoup (.var .z)))
          (Cren c (ρ.comp Ren.wk).lift (.app .stoup (.var .z)))))
    have ihb := proof_Cren_toCmp U b (ρ.comp (Ren.wk (A := .sum A₁ B₁))).lift
      (.app (.stoup (L := .arr C)) (.var .z))
    have ihc := proof_Cren_toCmp U c (ρ.comp (Ren.wk (A := .sum A₁ B₁))).lift
      (.app (.stoup (L := .arr C)) (.var .z))
    cps_simp at iha ihb ihc ⊢
    simp only [← EEC.Ren.lift_comp] at ihb ihc ⊢
    -- the continuation `z. k(z)` of the branches is `k`, by ⇒-η
    have eta : ∀ {X : S.Ty} {t : EEC.Cmp S (ofCtx (X :: Ty.sum A₁ B₁ :: Δ))
        (some (.arr (ofTy C) .ans)) .ans} {t' : EEC.Cmp S (ofCtx (X :: Ty.sum A₁ B₁ :: Δ))
        (some (.arr (ofTy C) .ans)) .ans},
        CEq U t (t'.ssubst (.lam (.app .stoup (.var .z)))) → CEq U t t' := fun h =>
      h.trans ((CEq.ssubst_right _ (CEq.arr_eta .stoup)).trans (.of_eq (EEC.Cmp.ssubst_stoup _)))
    refine iha.trans (CEq.ssubst_right _ (.lam_congr ?_))
    refine (CEq.slet_beta _ _).trans ?_
    simp only [EEC.Cmp.ssubst, EEC.Cmp.ren, EEC.Cmp.ren_ren, ← EEC.Ren.lift_comp]
    exact .case_congr (.refl _) (CEq.ssubst_left (eta ihb) _) (CEq.ssubst_left (eta ihc) _)
  -- `Ec⟦a₁⟧[λw. abort w/k]`
  | _, _, _, _, L, .abort a, ρ, r => by
    have iha := proof_Cren_toCmp U a ρ (.abort (L := L) (.var .z))
    cps_simp at iha ⊢
    exact iha
  -- `Ec⟦a₁⟧[fix (λy. r) (k'. λx. Ec⟦b⟧[λw. d(w, k')/k])/k] = Ec⟦a₁⟧[Loop(b; y. r)/k]`, and
  -- `C⟦a₁⟧(x₀. Loop(b; y. r)(x₀)) = Ec⟦a₁⟧[λx₀. Loop(b; y. r)(x₀)/k]`
  | _, _, Δ, _, L, .iter (A := A₁) (B := B₁) a b, ρ, r => by
    have iha := proof_Cren_toCmp U a ρ (.app (.fix (.lam r.wk₁)
        (.lam (Cren b (ρ.comp (Ren.wk (A := A₁))).lift
          (.case (.var .z) (.app (.fst .stoup) (.var .z)) (.app (.snd .stoup) (.var .z))))))
        (.var .z))
    have ihb := proof_Cren_toCmp U b (ρ.comp (Ren.wk (A := A₁))).lift
          (.case (.var .z) (.app (.fst (.stoup (L := .prod (.arr B₁) (.arr A₁)))) (.var .z))
            (.app (.snd .stoup) (.var .z)))
    cps_simp at iha ihb ⊢
    -- `Loop(b; y. r)`, and `λx₀. Loop(x₀) = Loop` by ⇒-η
    have eta := CEq.arr_eta (U := U)
      (EEC.Cmp.fix (L := .arr (ofTy B₁)) (M := .arr (ofTy A₁)) (.lam r.toCmp)
        (.lam ((b.Ec.ren ρ.emb.lift).ssubst (.lam (.case (.var .z) (.app (.fst .stoup) (.var .z))
          (.app (.snd .stoup) (.var .z)))))))
    simp only [EEC.Cmp.ren, EEC.Val.ren, EEC.Cmp.ssubst_ren, EEC.Cmp.ren_ren, EEC.Ren.lift_z,
      ← EEC.Ren.lift_comp] at eta
    exact iha.trans (CEq.ssubst_right _
      ((CEq.lam_congr (.app_congr (.fix_congr (.refl _) (.lam_congr ihb)) (.refl _))).trans eta))

end Tm

end SSA
