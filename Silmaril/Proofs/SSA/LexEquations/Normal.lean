module

public import Silmaril.SSA.LexEquations.Normal.Defs

/-! Normalize using the unextended rules and separate constructor values in λ_iter. -/

public section

namespace SSA.LexEquations.Proofs

open Tm

variable {S : Sig} {Γ Δ L : Ctx S} {A B C : S.Ty}

private theorem vrefl (v : Tm S .pure Γ A) : ValueEq v v :=
  .refl _ (Fragment.fits_up _ v)

private theorem vstep {v w : Tm S .pure Γ A} (h : ExprRule v.up w.up) : ValueEq v w :=
  .step h (Fragment.fits_up _ v) (Fragment.fits_up _ w)

private theorem vlet {v w : Tm S .pure Γ A} {t u : Tm S .pure (A :: Γ) B}
    (h : ValueEq v w) (k : ValueEq t u) : ValueEq (let_ v t) (let_ w u) := by
  simpa only [ValueEq, up] using ExprEq.let_congr h k

private theorem beta (v : Tm S .pure Γ A) (b : Tm S .pure (A :: Γ) B) :
    ValueEq (let_ v b) (b.subst₁ v) := by
  apply vstep
  simp only [up, up_subst₁]
  exact .let_beta _ _

private theorem beta_pair (v : Tm S .pure Γ A) (w : Tm S .pure Γ B)
    (b : Tm S .pure (B :: A :: Γ) C) :
    ValueEq (letpair (pair v w) b) (b.subst₂ v w) := by
  have h : ValueEq (letpair (pair v w) b) (let_ v (let_ w.wk b)) := by
    apply vstep
    simp only [up, up_wk]
    exact .pair_beta _ _ _
  rw [subst₂_eq']
  exact h.trans ((vlet (vrefl _) (beta _ _)).trans (beta _ _))

private theorem ncons {σ : Subst Γ []} (h : NormalEnv σ) {v : Tm S .pure [] A}
    (hv : Normal v) : NormalEnv (σ.cons v)
  | _, .z => hv
  | _, .s x => h x

theorem normalize [IsEmpty S.POp] (v : Tm S .pure Γ A) (σ : Subst Γ []) (h : NormalEnv σ) :
    ∃ n, Normal n ∧ ValueEq (v.subst σ) n := by
  fun_induction Tm.up (ε := .imp) v
  case case1 x =>
    exact ⟨σ x, h x, by simpa only [Tm.subst, up_pure] using vrefl (σ x)⟩
  case case2 p _ _ => exact (IsEmpty.false p).elim
  case case3 a b i j =>
    obtain ⟨x, hx, ex⟩ := i σ h
    obtain ⟨y, hy, ey⟩ := j _ (ncons h hx)
    rw [← subst_lift_subst₁] at ey
    exact ⟨y, hy, (vlet ex (vrefl _)).trans ((beta _ _).trans ey)⟩
  case case4 => exact ⟨_, .unit, vrefl _⟩
  case case5 i j =>
    obtain ⟨x, hx, ex⟩ := i σ h
    obtain ⟨y, hy, ey⟩ := j σ h
    exact ⟨pair x y, .pair hx hy, by simpa only [ValueEq, Tm.subst, up] using ExprEq.pair_congr ex ey⟩
  case case6 a c i j =>
    obtain ⟨n, hn, en⟩ := i σ h
    cases hn with
    | @pair _ _ x y hx hy =>
      obtain ⟨z, hz, ez⟩ := j _ (ncons (ncons h hx) hy)
      have hp := beta_pair x y (c.subst σ.lift.lift)
      simp only [subst₂, subst_subst, Subst.lift_comp_cons, Subst.comp_id] at hp
      refine ⟨z, hz, ExprEq.trans ?_ (hp.trans ez)⟩
      simpa only [ValueEq, Tm.subst, up] using ExprEq.letpair_congr en (vrefl (c.subst σ.lift.lift))
  case case7 B _ i =>
    obtain ⟨x, hx, ex⟩ := i σ h
    exact ⟨inl x, .inl hx, by simpa only [ValueEq, Tm.subst, up] using ExprEq.inl_congr (B := B) ex⟩
  case case8 A _ _ i =>
    obtain ⟨x, hx, ex⟩ := i σ h
    exact ⟨inr x, .inr hx, by simpa only [ValueEq, Tm.subst, up] using ExprEq.inr_congr (A := A) ex⟩
  case case9 a b c i j k =>
    obtain ⟨n, hn, en⟩ := i σ h
    have e : ValueEq ((case a b c).subst σ) (case n (b.subst σ.lift) (c.subst σ.lift)) := by
      simpa only [ValueEq, Tm.subst, up] using ExprEq.case_congr en (vrefl _) (vrefl _)
    cases hn with
    | inl hx =>
      obtain ⟨z, hz, ez⟩ := j _ (ncons h hx)
      rw [← subst_lift_subst₁] at ez
      refine ⟨z, hz, e.trans (ExprEq.trans ?_ ((beta _ _).trans ez))⟩
      apply vstep
      simp only [up]
      exact .case_beta_l _ _ _
    | inr hx =>
      obtain ⟨z, hz, ez⟩ := k _ (ncons h hx)
      rw [← subst_lift_subst₁] at ez
      refine ⟨z, hz, e.trans (ExprEq.trans ?_ ((beta _ _).trans ez))⟩
      apply vstep
      simp only [up]
      exact .case_beta_r _ _ _
  case case10 i =>
    obtain ⟨_, hn, _⟩ := i σ h
    cases hn

theorem normal_closed [IsEmpty S.POp] (v : Tm S .pure [] A) :
    ∃ n, Normal n ∧ ValueEq v n := by
  simpa only [subst_id] using normalize v (Subst.id []) (fun _ x => nomatch x)

private theorem inl_inj {a b : Tm S .pure Γ A}
    (h : Eqv (inl (B := B) a.up) (inl b.up)) : Eqv a.up b.up := by
  let r : Tm S .imp (B :: Γ) A := a.up.wk
  exact (Eqv.let_eta _).symm.trans ((Eqv.case_beta_l _ (var .z) r).symm.trans
    ((Eqv.case_congr h (.refl _) (.refl _)).trans ((Eqv.case_beta_l _ _ _).trans (.let_eta _))))

private theorem inr_inj {a b : Tm S .pure Γ B}
    (h : Eqv (inr (A := A) a.up) (inr b.up)) : Eqv a.up b.up := by
  let l : Tm S .imp (A :: Γ) B := a.up.wk
  exact (Eqv.let_eta _).symm.trans ((Eqv.case_beta_r _ l (var .z)).symm.trans
    ((Eqv.case_congr h (.refl _) (.refl _)).trans ((Eqv.case_beta_r _ _ _).trans (.let_eta _))))

private theorem tag_disjoint [IsEmpty S.POp] {a : Tm S .pure [] A} {b : Tm S .pure [] B}
    (h : Eqv (inl a.up) (inr b.up)) : False := by
  let l : Tm S .imp [A] (.sum .unit .unit) := .inl .unit
  let r : Tm S .imp [B] (.sum .unit .unit) := .inr .unit
  exact TypeModel.not_inl_eqv_inr S ((Eqv.case_beta_l_pure a l r).symm.trans
    ((Eqv.case_congr h (.refl _) (.refl _)).trans (Eqv.case_beta_r_pure b l r)))

private theorem project {a a' : Tm S .pure Γ A} {b b' : Tm S .pure Γ B}
    (h : Eqv (pair a.up b.up) (pair a'.up b'.up)) (c : Tm S .imp (B :: A :: Γ) C) :
    Eqv (c.subst₂ a b) (c.subst₂ a' b') :=
  (Eqv.pair_beta_pure a b c).symm.trans
    ((Eqv.letpair_congr h (.refl c)).trans (Eqv.pair_beta_pure a' b' c))

theorem normal_unique [IsEmpty S.POp] {v w : Tm S .pure [] A}
    (hv : Normal v) (hw : Normal w) (h : Eqv v.up w.up) : v = w := by
  induction hv with
  | unit => cases hw; rfl
  | pair _ _ il ir =>
    cases hw with
    | pair hl hr =>
      simp only [up] at h
      exact congrArg₂ pair (il hl (project h (.var (.s .z)))) (ir hr (project h (.var .z)))
  | inl _ ih =>
    cases hw <;> simp only [up] at h
    case inl h' => exact congrArg inl (ih h' (inl_inj h))
    case inr => exact (tag_disjoint h).elim
  | inr _ ih =>
    cases hw <;> simp only [up] at h
    case inl => exact (tag_disjoint h.symm).elim
    case inr h' => exact congrArg inr (ih h' (inr_inj h))

theorem closed_reflection [IsEmpty S.POp] {v w : Tm S .pure [] A} :
    Eqv v.up w.up ↔ ValueEq v w := by
  refine ⟨fun h => ?_, ExprEq.sound⟩
  obtain ⟨m, hm, em⟩ := normal_closed v
  obtain ⟨n, hn, en⟩ := normal_closed w
  have eq := normal_unique hm hn (em.sound.symm.trans (h.trans en.sound))
  cases eq
  exact em.trans en.symm

private theorem D_proj (x : Var L A) (v : Tm S .pure Γ A) {M : S.LTy}
    (t : Lbl S Γ M (lty L)) :
    (LTm.app (LTm.proj x t) v).D = t.D.subst₁ (exitTag x v) := by
  induction x with
  | z =>
    simp only [LTm.proj, LTm.D, substTop_subst₁, exitTag, Tm.subst₁, Tm.subst, Subst.cons, up_pure]
  | s x ih =>
    rw [LTm.proj, ih]
    simp only [LTm.D, substTop_subst₁, exitTag, Tm.subst₁, Tm.subst, Subst.cons, up_pure]

theorem D_br (x : Var L A) (a : Tm S .pure Γ A) :
    (Rgn.br x a).tr.D = (exitTag x a).up := by
  rw [Rgn.tr, D_proj]
  rfl

private theorem normal_tag (x : Var L A) {v : Tm S .pure [] A} (h : Normal v) :
    Normal (exitTag x v) := by
  induction x with
  | z => exact .inr h
  | s _ ih => exact .inl (ih h)

private theorem br_eq_of_tag (x : Var L A) (y : Var L B) {v : Tm S .pure Γ A} {w : Tm S .pure Γ B}
    (h : exitTag x v = exitTag y w) : Rgn.br x v = Rgn.br y w := by
  induction x generalizing B with
  | z => cases y <;> cases h; rfl
  | s x ih =>
    cases y with
    | z => cases h
    | s y =>
      have h' := ih y (Tm.inl.inj h)
      cases h'
      rfl

theorem normal_exit_unique [IsEmpty S.POp] (x : Var L A) (y : Var L B)
    {v : Tm S .pure [] A} {w : Tm S .pure [] B} (hv : Normal v) (hw : Normal w)
    (h : Rgn.Eqv (.br x v) (.br y w)) : Rgn.br x v = Rgn.br y w := by
  have e := LEqv.iff_D_reg.mp h
  rw [D_br, D_br] at e
  exact br_eq_of_tag x y (normal_unique (normal_tag x hv) (normal_tag y hw) e)

theorem pure_tree_paper {r : Rgn S Γ L} (h : PureTree r) : IsPaper r := by
  induction h <;> simp_all [IsPaper, widen, Fragment.fits_up]

private theorem rbeta (v : Tm S .pure Γ A) {r : Rgn S (A :: Γ) L} (h : IsPaper r) :
    RegionEq (.let_ v r) (r.subst₁ v) :=
  .step (.let_beta _ _) ⟨Fragment.fits_up _ v, h⟩ (h.subst _)

private theorem rbeta_cons (v : Tm S .pure Δ A) {r : Rgn S (A :: Γ) L} (h : IsPaper r)
    (σ : Subst Γ Δ) : RegionEq (.let_ v (r.subst σ.lift)) (r.subst (σ.cons v)) := by
  simpa only [Rgn.subst₁, region_subst_comp, Subst.lift_comp_cons, Subst.comp_id] using
    rbeta v (h.subst σ.lift)

private theorem rbeta_pair (v : Tm S .pure Δ A) (w : Tm S .pure Δ B)
    {r : Rgn S (B :: A :: Γ) L} (h : IsPaper r) (σ : Subst Γ Δ) :
    RegionEq (.letpair (pair v w) (r.subst σ.lift.lift)) (r.subst ((σ.cons v).cons w)) := by
  have h' := h.subst σ.lift.lift
  have eq := RegionEq.step (.letpair_pair v w (r.subst σ.lift.lift))
    ⟨Fragment.fits_up _ _, h'⟩ ⟨Fragment.fits_up _ _, Fragment.fits_up _ _, h'⟩
  have mid := rbeta v (r := .let_ w.wk (r.subst σ.lift.lift)) ⟨Fragment.fits_up _ _, h'⟩
  simp only [Rgn.subst₁, Rgn.subst, wk_subst_cons, Tm.subst_id, region_subst_comp, ← Subst.lift_comp,
    Subst.lift_comp_cons, Subst.comp_id] at mid
  exact eq.trans (mid.trans (rbeta_cons w h (σ.cons v)))

theorem tree_normalize [IsEmpty S.POp] {r : Rgn S Γ L} (hr : PureTree r)
    (σ : Subst Γ []) (h : NormalEnv σ) :
    ∃ (A : S.Ty) (x : Var L A) (a : Tm S .pure [] A), Normal a ∧ RegionEq (r.subst σ) (.br x a) := by
  induction hr with
  | br x a =>
    obtain ⟨n, hn, e⟩ := normalize a σ h
    exact ⟨_, x, n, hn, RegionEq.br_congr x e.weaken⟩
  | let_ a hr ih =>
    obtain ⟨n, hn, e⟩ := normalize a σ h
    obtain ⟨_, x, v, hv, k⟩ := ih _ (ncons h hn)
    have hp := pure_tree_paper hr
    refine ⟨_, x, v, hv, RegionEq.trans ?_ ((rbeta_cons n hp σ).trans k)⟩
    exact .let_congr e.weaken (.refl _ (hp.subst _))
  | letpair a hr ih =>
    obtain ⟨n, hn, e⟩ := normalize a σ h
    cases hn with
    | @pair _ _ v w hv hw =>
      obtain ⟨_, x, y, hy, k⟩ := ih _ (ncons (ncons h hv) hw)
      have hp := pure_tree_paper hr
      refine ⟨_, x, y, hy, RegionEq.trans ?_ ((rbeta_pair v w hp σ).trans k)⟩
      exact .letpair_congr e.weaken (.refl _ (hp.subst _))
  | @case _ _ _ _ a l r hl hr il ir =>
    obtain ⟨n, hn, e⟩ := normalize a σ h
    have pl := pure_tree_paper hl
    have pr := pure_tree_paper hr
    have eq : RegionEq ((Rgn.case a l r).subst σ) (.case n (l.subst σ.lift) (r.subst σ.lift)) :=
      .case_congr e.weaken (.refl _ (pl.subst _)) (.refl _ (pr.subst _))
    cases hn with
    | @inl _ _ v hv =>
      obtain ⟨_, x, y, hy, k⟩ := il _ (ncons h hv)
      have b := rbeta_cons v pl σ
      exact ⟨_, x, y, hy, eq.trans ((RegionEq.step (.case_inl _ _ _)
        eq.endpoints.2 b.endpoints.1).trans (b.trans k))⟩
    | @inr _ _ v hv =>
      obtain ⟨_, x, y, hy, k⟩ := ir _ (ncons h hv)
      have b := rbeta_cons v pr σ
      exact ⟨_, x, y, hy, eq.trans ((RegionEq.step (.case_inr _ _ _)
        eq.endpoints.2 b.endpoints.1).trans (b.trans k))⟩

theorem tree_closed [IsEmpty S.POp] {r : Rgn S [] L} (hr : PureTree r) :
    ∃ (A : S.Ty) (x : Var L A) (a : Tm S .pure [] A), Normal a ∧ RegionEq r (.br x a) := by
  simpa only [region_subst_id] using tree_normalize hr (Subst.id []) (fun _ x => nomatch x)

theorem returns_reflection [IsEmpty S.POp] {r s : Rgn S [] L} {x : Var L A} {y : Var L B}
    {v : Tm S .pure [] A} {w : Tm S .pure [] B}
    (hr : RegionEq r (.br x v)) (hs : RegionEq s (.br y w)) :
    Rgn.Eqv r s ↔ RegionEq r s := by
  refine ⟨fun h => ?_, RegionEq.sound⟩
  obtain ⟨m, hm, em⟩ := normal_closed v
  obtain ⟨n, hn, en⟩ := normal_closed w
  have er := hr.trans (RegionEq.br_congr x em.weaken)
  have es := hs.trans (RegionEq.br_congr y en.weaken)
  rw [normal_exit_unique x y hm hn (er.sound.symm.trans (h.trans es.sound))] at er
  exact er.trans es.symm

theorem tree_reflection [IsEmpty S.POp] {r s : Rgn S [] L} (hr : PureTree r) (hs : PureTree s) :
    Rgn.Eqv r s ↔ RegionEq r s := by
  obtain ⟨_, _, _, _, er⟩ := tree_closed hr
  obtain ⟨_, _, _, _, es⟩ := tree_closed hs
  exact returns_reflection er es

end SSA.LexEquations.Proofs
