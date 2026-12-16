module

public import Silmaril.SSA.LexicalReflection.Substitution.Thms

/-! Label closure in the independent lexical theory of Ghalayini and Krishnaswami. -/

public section

namespace SSA.LexicalReflection.Proofs

open Rgn LexEquations LexicalComparison

variable {S : Sig} {Γ K L M N : Ctx S} {A B : S.Ty}

private theorem post_cfgs (W : Blocks S Γ L N) (κ : Ren L K) :
    post (cfgs W) κ = pre (Ren.appLift N κ) (cfgs (post W (Ren.appLift N κ))) := by
  funext A x
  simp only [post, pre, cfgs, lren, Rgn.ren_lren]

private theorem post_ext (f : LSubst S Γ N (M ++ L)) (κ : Ren L K) :
    post (LSubst.ext M f) (Ren.appLift M κ) =
      pre (Ren.appLift N κ) (LSubst.ext M (post f (Ren.appLift M κ))) := by
  funext A x
  refine Var.appCases N (motive := fun z =>
    post (LSubst.ext M f) (Ren.appLift M κ) z =
      pre (Ren.appLift N κ) (LSubst.ext M (post f (Ren.appLift M κ))) z) ?_ ?_ x
  · intro y
    simp only [post, pre, Ren.appLift_appL, LSubst.ext, Var.appCases_appL]
  · intro y
    simp only [post, pre, Ren.appLift_appR, LSubst.ext, Var.appCases_appR, lren]

private theorem contr_comp (κ : Ren L K) :
    (Ren.contr [A]).comp (Ren.appLift [A] κ) =
      (Ren.appLift [A] (Ren.appLift [A] κ)).comp (Ren.contr [A]) := by
  funext B x
  cases x with
  | z => rfl
  | s y => cases y <;> rfl

private theorem rule_lren {r s : Rgn S Γ L} (h : RegionRule r s) (κ : Ren L K) :
    RegionRule (r.lren κ) (s.lren κ) := by
  cases h
  case initial x => exact .initial x _ _
  all_goals simp only [lren, ← Rgn.ren_lren, Rgn.subst₁, ← lren_subst,
    Ren.appLift_appL, Ren.appLift_appR]
  case let_beta => exact .let_beta _ _
  case let_let => exact .let_let _ _ _
  case let_op => exact .let_op _ _ _
  case let_pop => exact .let_pop _ _ _
  case let_abort => exact .let_abort _ _
  case let_letpair => exact .let_letpair _ _ _
  case let_case => exact .let_case _ _ _ _
  case letpair_pair => exact .letpair_pair _ _ _
  case letpair_bind => exact .letpair_bind _ _
  case case_inl => exact .case_inl _ _ _
  case case_inr => exact .case_inr _ _ _
  case case_bind => exact .case_bind _ _ _
  case cfg_beta₁ => exact .cfg_beta₁ _ _ _
  case cfg_beta₂ => exact .cfg_beta₂ _ _ _
  case cfg_eta =>
    rw [lsubst_lren, post_cfgs, ← lren_lsubst]
    exact .cfg_eta _ _
  case codiag r w =>
    simp only [Rgn.lren_lren, contr_comp]
    simp only [← Rgn.lren_lren]
    exact .codiag _ (post w (Ren.appLift _ (Ren.appLift _ κ)))
  case dinat r f g =>
    simp only [lsubst_lren, post_wk, post_ext]
    have e := RegionRule.dinat (r.lren (Ren.appLift _ κ))
      (post f (Ren.appLift _ κ)) (post g (Ren.appLift _ κ))
    simp only [post, lren_lsubst] at e
    exact e

private theorem lren_one (r : Rgn S (A :: Γ) (A :: L)) (κ : Ren L K) (x : Var [A] B) :
    (Blocks.one r x).lren (Ren.appLift [A] κ) = Blocks.one (r.lren κ.lift) x := by
  cases x with
  | z => rfl
  | s y => nomatch y

private theorem lren_wk (r : Rgn S Γ (A :: L)) (κ : Ren L K) :
    (r.lren (Ren.wk (A := B)).lift).lren κ.lift.lift =
      (r.lren κ.lift).lren Ren.wk.lift := by
  simp only [Rgn.lren_lren, ← Ren.lift_comp, Ren.wk_comp_lift]

/-- Rename arbitrary exits throughout an independent paper derivation. -/
theorem region_lren {r s : Rgn S Γ L} (h : RegionEq r s) (κ : Ren L K) :
    RegionEq (r.lren κ) (s.lren κ) := by
  induction h generalizing K with
  | step h hr hs => exact .step (rule_lren h κ) (hr.lren κ) (hs.lren κ)
  | refl r hr => exact .refl _ (hr.lren κ)
  | symm _ ih => exact (ih κ).symm
  | trans _ _ ih ik => exact (ih κ).trans (ik κ)
  | let_congr he _ ih => exact .let_congr he (ih κ)
  | letpair_congr he _ ih => exact .letpair_congr he (ih κ)
  | case_congr he _ _ il ir => exact .case_congr he (il κ) (ir κ)
  | wh_congr _ _ ih iw =>
    exact .wh_congr (ih (Ren.appLift _ κ)) (fun _ x => iw x (Ren.appLift _ κ))
  | uni e s t r hr hs ht _ ih =>
    have k := ih κ.lift
    simp only [lren, ← Rgn.ren_lren, lren_one] at k ⊢
    simp only [Ren.appLift, lren_wk, Ren.lift] at k ⊢
    exact .uni e _ _ _ (hr.lren κ.lift) (hs.lren κ.lift) (ht.lren κ.lift) k

private theorem agree_wk {f g : LSubst S Γ K L}
    (h : ∀ ⦃A : S.Ty⦄ (x : Var K A), RegionEq (f x) (g x)) :
    ∀ ⦃A : S.Ty⦄ (x : Var K A), RegionEq (f.wk (B := B) x) (g.wk x) :=
  fun _ x => (h x).ren Ren.wk.lift

private theorem agree_up {f g : LSubst S Γ K L}
    (h : ∀ ⦃A : S.Ty⦄ (x : Var K A), RegionEq (f x) (g x)) (N : Ctx S) :
    ∀ ⦃A : S.Ty⦄ (x : Var (N ++ K) A), RegionEq (f.up N x) (g.up N x) := by
  intro A x
  refine Var.appCases N (motive := fun z => RegionEq (f.up N z) (g.up N z)) ?_ ?_ x
  · intro y
    simp only [LSubst.up, Var.appCases_appL]
    exact .refl _ trivial
  · intro y
    simp only [LSubst.up, Var.appCases_appR]
    exact region_lren (h y) _

/-- Pointwise proofs suffice to rewrite a family of label images. -/
theorem lsubst_congr {r : Rgn S Γ K} (hr : IsPaper r) {f g : LSubst S Γ K L}
    (h : ∀ ⦃A : S.Ty⦄ (x : Var K A), RegionEq (f x) (g x)) :
    RegionEq (r.lsubst f) (r.lsubst g) := by
  induction r generalizing L with
  | br x a => exact (h x).subst _
  | let_ _ _ ih => exact .let_congr (.refl _ hr.1) (ih hr.2 (agree_wk h))
  | letpair _ _ ih => exact .letpair_congr (.refl _ hr.1) (ih hr.2 (agree_wk (agree_wk h)))
  | case _ _ _ il ir =>
    exact .case_congr (.refl _ hr.1) (il hr.2.1 (agree_wk h)) (ir hr.2.2 (agree_wk h))
  | wh N _ _ ir iw =>
    exact .wh_congr (ir hr.1 (agree_up h N)) fun _ x => iw x (hr.2 x) (agree_wk (agree_up h N))

/-- CFG η on admissible endpoints. -/
theorem cfg_eta (r : Rgn S Γ (N ++ L)) (W : Blocks S Γ L N) (hr : IsPaper r)
    (hw : ∀ ⦃A : S.Ty⦄ (x : Var N A), IsPaper (W x)) :
    RegionEq (.wh N r W) (r.lsubst (cfgs W)) := by
  exact .step (.cfg_eta r W) ⟨hr, hw⟩ (hr.lsubst _ fun _ _ => ⟨trivial, fun _ x => (hw x).ren _⟩)

/-- Entering a block unfolds its body at the supplied pure argument. -/
theorem enter (W : Blocks S Γ L N) (hw : ∀ ⦃A : S.Ty⦄ (x : Var N A), IsPaper (W x))
    (x : Var N A) (v : Tm S .pure Γ A) :
    RegionEq (.wh N (.br x.appL v) W) (.wh N ((W x).subst₁ v) W) := by
  have e := RegionEq.beta v (hw x)
  exact (RegionEq.step (.cfg_beta₁ x v W) ⟨trivial, hw⟩ ⟨e.endpoints.1, hw⟩).trans
    (.wh_congr e (fun _ y => .refl _ (hw y)))

/-- An unused ambient binder below a parameter cancels with parameter substitution. -/
theorem wk_var (r : Rgn S (A :: Γ) L) :
    (r.ren Ren.wk.lift).subst₁ (.var .z) = r := by
  unfold Rgn.subst₁
  rw [ren_subst]
  have e : Subst.renL (Ren.wk (A := A)).lift ((Subst.id (A :: Γ)).cons (.var .z)) =
      Subst.id (A :: Γ) := by funext B x; cases x <;> rfl
  rw [e, region_subst_id]

/-- Explicit nonrecursive exit binding realizes simultaneous label substitution. -/
theorem sletWh_eq {r : Rgn S Γ K} (hr : IsPaper r) (f : LSubst S Γ K L)
    (hf : ∀ ⦃A : S.Ty⦄ (x : Var K A), IsPaper (f x)) :
    RegionEq (sletWh K f r) (r.lsubst f) := by
  refine (cfg_eta (r.lren Ren.appL) (post f (Ren.appR K)) (hr.lren _)
    (fun _ x => (hf x).lren _)).trans ?_
  rw [lren_lsubst]
  refine lsubst_congr hr ?_
  intro A x
  let W : Blocks S (A :: Γ) L K := (post f (Ren.appR K)).wk
  have hw : ∀ ⦃B : S.Ty⦄ (y : Var K B), IsPaper (W y) := fun _ y => ((hf y).lren _).ren _
  refine (enter W hw x (.var .z)).trans ?_
  change RegionEq (.wh K ((((f x).lren (Ren.appR K)).ren Ren.wk.lift).subst₁ (.var .z)) W) (f x)
  rw [wk_var]
  exact paper_wh_dead (f x) W (hf x) hw

/-- Compose a paper derivation with pointwise related parameterized continuations.
This is a derived rule, including when the proof uses uniformity. -/
theorem region_lsubst {r s : Rgn S Γ K} (h : RegionEq r s) {f g : LSubst S Γ K L}
    (e : ∀ ⦃A : S.Ty⦄ (x : Var K A), RegionEq (f x) (g x)) :
    RegionEq (r.lsubst f) (s.lsubst g) := by
  refine (sletWh_eq h.endpoints.1 f (fun _ x => (e x).endpoints.1)).symm.trans
    (RegionEq.trans ?_ (sletWh_eq h.endpoints.2 g (fun _ x => (e x).endpoints.2)))
  exact .wh_congr (region_lren h _) (fun _ x => region_lren (e x) _)

end SSA.LexicalReflection.Proofs
