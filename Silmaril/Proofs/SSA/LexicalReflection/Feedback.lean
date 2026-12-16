module

public import Silmaril.SSA.LexicalReflection.Feedback.Defs

public section

namespace SSA.LexicalReflection.Proofs

open Rgn LexEquations

variable {S : Sig} {Γ Δ K L : Ctx S} {A B C : S.Ty}

theorem branch_paper {k : Rgn S (A :: Γ) L} {l : Rgn S (B :: Γ) L}
    (hk : IsPaper k) (hl : IsPaper l) : IsPaper (branch k l) := by
  exact ⟨Fragment.fits_up _ _, hk.ren _, hl.ren _⟩

theorem branch_congr {k k' : Rgn S (A :: Γ) L} {l l' : Rgn S (B :: Γ) L}
    (h : RegionEq k k') (e : RegionEq l l') : RegionEq (branch k l) (branch k' l') := by
  exact .case_congr (.refl _ (Fragment.fits_up _ _)) (h.ren _) (e.ren _)

theorem branch_ren (k : Rgn S (A :: Γ) L) (l : Rgn S (B :: Γ) L) (ρ : Ren Γ Δ) :
    (branch k l).ren ρ.lift = branch (k.ren ρ.lift) (l.ren ρ.lift) := by
  simp only [branch, Rgn.ren, Tm.ren, Ren.lift, Rgn.ren_ren, ← Ren.lift_comp, Ren.wk_comp_lift]

theorem branch_lren (k : Rgn S (A :: Γ) K) (l : Rgn S (B :: Γ) K) (κ : Ren K L) :
    (branch k l).lren κ = branch (k.lren κ) (l.lren κ) := by
  simp only [branch, Rgn.lren, Rgn.ren_lren]

theorem branch_subst₁ (k : Rgn S (A :: Γ) L) (l : Rgn S (B :: Γ) L)
    (v : Tm S .pure Γ (.sum A B)) : (branch k l).subst₁ v = .case v k l := by
  simp only [branch, Rgn.subst₁, Rgn.subst, Tm.subst, Subst.cons, Tm.up_pure, wk_cancel]

private theorem lift_lsubst (k : Rgn S (A :: Γ) K) (f : LSubst S Γ K L) :
    (k.ren (Ren.wk (A := B)).lift).lsubst f.wk.wk = (k.lsubst f.wk).ren Ren.wk.lift := by
  rw [lsubst_ren]
  congr 1
  funext C x
  simp only [LSubst.wk, Rgn.ren_ren, ← Ren.lift_comp, Ren.wk_comp_lift]

theorem branch_lsubst (k : Rgn S (A :: Γ) K) (l : Rgn S (B :: Γ) K) (f : LSubst S Γ K L) :
    (branch k l).lsubst f.wk = branch (k.lsubst f.wk) (l.lsubst f.wk) := by
  simp only [branch, lsubst, lift_lsubst]

theorem route_lsubst (f : LSubst S Γ [A, B] L) :
    (route B A).lsubst f.wk = branch (f (.s .z)) (f .z) := by
  change (branch (jump (.s .z)) (jump .z)).lsubst f.wk = _
  rw [branch_lsubst]
  simp only [jump, lsubst, LSubst.wk, wk_var]

theorem bind_branch (k : Rgn S (A :: Γ) [C]) (l : Rgn S (B :: Γ) [C]) (m : Rgn S (C :: Γ) L) :
    bindR (branch k l) (m.ren Ren.wk.lift) =
      branch (bindR k (m.ren Ren.wk.lift)) (bindR l (m.ren Ren.wk.lift)) := by
  simp only [bindR, ← single_wk, branch_lsubst]

theorem inject_left (k : Rgn S (A :: Γ) L) (l : Rgn S (B :: Γ) L)
    (hk : IsPaper k) (hl : IsPaper l) :
    RegionEq (bindR (ret (.inl (.var .z))) ((branch k l).ren Ren.wk.lift)) k := by
  rw [ret_bind, branch_ren, branch_subst₁]
  simpa only [wk_var] using case_left (.var .z) (k.ren Ren.wk.lift)
    (l.ren Ren.wk.lift) (hk.ren _) (hl.ren _)

theorem inject_right (k : Rgn S (A :: Γ) L) (l : Rgn S (B :: Γ) L)
    (hk : IsPaper k) (hl : IsPaper l) :
    RegionEq (bindR (ret (.inr (.var .z))) ((branch k l).ren Ren.wk.lift)) l := by
  rw [ret_bind, branch_ren, branch_subst₁]
  simpa only [wk_var] using case_right (.var .z) (k.ren Ren.wk.lift)
    (l.ren Ren.wk.lift) (hk.ren _) (hl.ren _)

theorem loop_lsubst (r : Rgn S Γ [A]) (s : Rgn S (A :: Γ) (A :: K)) (f : LSubst S Γ K L) :
    (loop r s).lsubst f = loop r (s.lsubst (f.up [A]).wk) := by
  have head : pre Ren.appL (f.up [A]) = LSubst.ofRen (Ren.appL (K := L)) :=
    single_ext _ _ rfl
  simp only [loop, lsubst, lren_lsubst, head, lsubst_ofRen]
  exact congrArg (wh [A] _) (single_ext _ _ rfl)

theorem call_paper (s : Rgn S (A :: Γ) (A :: L)) (hs : IsPaper s) : IsPaper (call s) := by
  exact ⟨trivial, fun _ x => match x with | .z => hs.ren _⟩

theorem one_wk (s : Rgn S (A :: Γ) (A :: L)) :
    LSubst.wk (B := B) (Blocks.one s) = Blocks.one (s.ren Ren.wk.lift) := by
  exact single_ext _ _ rfl

theorem wh_replace (r : Rgn S Γ (A :: L)) (s : Rgn S (A :: Γ) (A :: L))
    (hr : IsPaper r) (hs : IsPaper s) :
    RegionEq (.wh [A] r (Blocks.one s)) (r.lsubst (replace (call s))) := by
  refine (cfg_eta r (Blocks.one s) hr (fun _ x => match x with | .z => hs)).trans
    (lsubst_congr hr ?_)
  intro B x
  change RegionEq (.wh [A] (.br x (.var .z)) (LSubst.wk (Blocks.one s))) (replace (call s) x)
  rw [one_wk]
  cases x with
  | z => exact .refl _ (call_paper s hs)
  | s x =>
    exact .step (.cfg_beta₂ x _ _) ⟨trivial, fun _ y => match y with | .z => hs.ren _⟩ trivial

theorem loop_bind (r : Rgn S Γ [A]) (s : Rgn S (A :: Γ) (A :: L))
    (hr : IsPaper r) (hs : IsPaper s) : RegionEq (loop r s) (bindR r (call s)) := by
  have e := wh_replace (r.lren Ren.appL) s (hr.lren _) hs
  rw [lren_lsubst, show pre Ren.appL (replace (call s)) = single (call s) from single_ext _ _ rfl] at e
  exact e

theorem call_unfold (s : Rgn S (A :: Γ) (A :: L)) (hs : IsPaper s) :
    RegionEq (call s) (s.lsubst (replace (call (s.ren Ren.wk.lift)))) := by
  let w := s.ren (Ren.wk (A := A)).lift
  have h := enter (Blocks.one w) (fun _ x => match x with | .z => hs.ren _) .z (.var .z)
  change RegionEq (call s) (.wh [A] ((s.ren Ren.wk.lift).subst₁ (.var .z)) (Blocks.one w)) at h
  rw [wk_var] at h
  exact h.trans (wh_replace s w hs (hs.ren _))

theorem loop_paper (r : Rgn S Γ [A]) (s : Rgn S (A :: Γ) (A :: L))
    (hr : IsPaper r) (hs : IsPaper s) : IsPaper (loop r s) := by
  exact ⟨hr.lren _, fun _ x => match x with | .z => hs⟩

theorem loop_diagonal (r : Rgn S Γ [A]) (s : Rgn S (A :: Γ) (A :: A :: L))
    (hr : IsPaper r) (hs : IsPaper s) :
    RegionEq (loop r (call s)) (loop r (s.lren (Ren.contr [A]))) := by
  have rule := RegionRule.codiag (r.lren (Ren.appL (K := L))) (Blocks.one s)
  have first : (fun _ x => wh [A] (br x.appL (.var .z))
        fun _ y => (Blocks.one s y).ren Ren.wk.lift) = Blocks.one (call s) := by
    apply single_ext
    change wh [A] _ (LSubst.wk (Blocks.one s)) = _
    rw [one_wk]
    rfl
  have second : (fun _ y => (Blocks.one s y).lren (Ren.contr [A])) =
      Blocks.one (s.lren (Ren.contr [A])) := single_ext _ _ rfl
  rw [first, second] at rule
  exact .step rule (loop_paper _ _ hr (call_paper _ hs)) (loop_paper _ _ hr (hs.lren _))

private theorem call_jump (v : Tm S .pure (A :: Γ) B) :
    RegionEq (call (.br (.s .z) v : Rgn S (A :: Γ) (A :: B :: L))) (.br .z v) := by
  have e := call_unfold (.br (.s .z) v : Rgn S (A :: Γ) (A :: B :: L)) trivial
  simpa only [lsubst, replace, jump, Rgn.subst₁, Rgn.subst, Tm.subst, Subst.cons, Tm.up_pure] using e

theorem redirect (r : Rgn S Γ (A :: L)) (v : Tm S .pure (A :: Γ) B) (hr : IsPaper r) :
    RegionEq (.wh [A] (r.lren Ren.wk.lift) (Blocks.one (.br (.s .z) v)))
      (r.lsubst (LSubst.ext [B] (single (.br .z v)))) := by
  refine (wh_replace (L := B :: L) (r.lren Ren.wk.lift) (.br (.s .z) v) (hr.lren _) trivial).trans ?_
  rw [lren_lsubst]
  refine lsubst_congr hr ?_
  intro C x
  cases x with
  | z => exact call_jump v
  | s x => exact .refl _ trivial

/-- Change state through a pure map. The commutation premise is itself
a paper derivation, with the new state substituted on the left. -/
theorem loop_uniform (v : Tm S .pure (A :: Γ) B)
    (s : Rgn S (B :: Γ) (B :: L)) (t : Rgn S (A :: Γ) (A :: L)) (r : Rgn S Γ [A])
    (hs : IsPaper s) (ht : IsPaper t) (hr : IsPaper r)
    (h : RegionEq ((s.ren Ren.wk.lift).subst₁ v)
      (t.lsubst (LSubst.ext [B] (single (.br .z (v.ren Ren.wk.lift)))))) :
    RegionEq (loop (bindR r (ret v)) s) (loop r t) := by
  have e := RegionEq.uni v s t (r.lren Ren.appL) (hr.lren _) hs ht
    ((RegionEq.beta v (hs.ren _)).trans (h.trans (redirect t _ ht).symm))
  refine RegionEq.trans ?_ e
  refine .wh_congr ?_ (fun _ x => match x with | .z => .refl _ hs)
  have d := redirect (r.lren (Ren.appL (K := L))) v (hr.lren _)
  rw [lren_lsubst] at d
  rw [bind_lren]
  have head : pre (Ren.appL (N := [A]) (K := L)) (LSubst.ext [B] (single (.br .z v))) =
      single ((ret v).lren Ren.appL) := single_ext _ _ rfl
  rw [head] at d
  exact d.symm

end SSA.LexicalReflection.Proofs
