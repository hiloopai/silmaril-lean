module

public import Silmaril.SSA.LexicalReflection.Feedback.Thms

public section

namespace SSA.LexicalReflection.Proofs

open Rgn LexEquations Tm

variable {S : Sig} {Γ Δ L : Ctx S} {A B C : S.Ty}

private theorem route_ren (ρ : Ren Γ Δ) : (route B A).ren ρ.lift = route B A := by rfl

private theorem route_subst (σ : Subst Γ Δ) : (route B A).subst σ.lift = route B A := by
  simp only [route, Rgn.subst, Tm.subst, Subst.lift, Tm.up]

theorem quote_case (a : Tm S .imp Γ (.sum A B))
    (b : Tm S .imp (A :: Γ) C) (c : Tm S .imp (B :: Γ) C) :
    quote (.case a b c) = bindR (quote a) (branch (quote b) (quote c)) := by
  rfl

theorem quote_iter (a : Tm S .imp Γ A) (b : Tm S .imp (A :: Γ) (.sum B A)) :
    quote (.iter a b) = loop (quote a) (bindR (quote b) (route B A)) := by
  rfl

theorem bind_jump (r : Rgn S Γ [A]) (κ : Ren [A] L) :
    bindR r (jump (κ .z)) = r.lren κ := by
  rw [← lsubst_ofRen]
  exact congrArg r.lsubst (single_ext _ _ rfl)

theorem quote_iter_bind (a : Tm S .imp Γ A) (b : Tm S .imp (A :: Γ) (.sum B A)) :
    RegionEq (quote (iter a b)) (quote (Tm.let_ a (iter (var .z) b.wk₁))) := by
  have e := loop_bind (quote a) (bindR (quote b) (route B A)) (quote_paper a)
    (bind_paper (quote_paper b) (route_paper B A))
  simpa only [quote, Tm.wk₁, quote_ren, call, jump, ret, bind_ren, route_ren] using e

theorem quote_iter_beta (a : Tm S .imp Γ A) (b : Tm S .imp (A :: Γ) (.sum B A)) :
    RegionEq (quote (iter a b))
      (quote (Tm.let_ a (.case b (var .z) (iter (var .z) b.wk₁₂)))) := by
  let s := bindR (quote b) (route B A)
  have hs : IsPaper s := bind_paper (quote_paper b) (route_paper _ _)
  refine (loop_bind _ s (quote_paper a) hs).trans (bind_congr (.refl _ (quote_paper a)) ?_)
  have e := call_unfold s hs
  simp only [s, bind_lsubst, route_lsubst, replace, call, bind_ren, route_ren,
    Rgn.ren_ren, ← Ren.lift_comp] at e
  simpa only [quote_case, quote, Tm.wk₁₂, quote_ren, s, call, bind_ren, route_ren, branch,
    jump, ret] using e

theorem quote_let_iter (a : Tm S .imp Γ A) (b : Tm S .imp (A :: Γ) (.sum B A))
    (c : Tm S .imp (B :: Γ) C) :
    RegionEq (quote (Tm.let_ (iter a b) c))
      (quote (iter a (.case b (.inl c.wk₁) (.inr (var .z))))) := by
  change RegionEq ((loop (quote a) (bindR (quote b) (route B A))).lsubst (single (quote c))) _
  rw [loop_lsubst, bind_lsubst, route_lsubst, quote_iter, quote_case, bind_assoc, bind_branch]
  apply loop_congr (.refl _ (quote_paper a))
  apply bind_congr (.refl _ (quote_paper b))
  apply branch_congr
  · rw [quote, bind_assoc]
    have e := inject_left (jump (L := [A, C]) (.s .z)) (jump .z)
      (Γ := B :: A :: Γ) trivial trivial
    refine RegionEq.trans ?_ (bind_congr (.refl _ (quote_paper _)) e.symm)
    rw [Tm.wk₁, quote_ren]
    change RegionEq (((quote c).lren Ren.wk).ren Ren.wk.lift)
      (bindR _ (jump (Ren.wk .z)))
    rw [bind_jump, ← Rgn.ren_lren]
    exact .refl _ (((quote_paper c).lren _).ren _)
  · have e := inject_right (jump (L := [A, C]) (.s .z)) (jump .z) (Γ := A :: Γ) trivial trivial
    simp only [quote, ret_bind]
    simp only [ret, Rgn.subst₁, Rgn.subst, Tm.subst, Subst.cons, Tm.up]
    exact e.symm

private def diagStep (b : Tm S .imp (A :: Γ) (.sum (.sum B A) A)) :
    Rgn S (A :: Γ) [A, A, B] :=
  bindR (quote b) (branch ((route B A).lren Ren.wk) (jump .z))

private theorem diag_inner (b : Tm S .imp (A :: Γ) (.sum (.sum B A) A)) :
    bindR (quote (iter (.var .z) b.wk₁)) (route B A) = call (diagStep b) := by
  rw [quote_iter, bindR, loop_lsubst, bind_lsubst, route_lsubst]
  simp only [call, diagStep, bind_ren, branch_ren, quote, Tm.wk₁, quote_ren]
  rfl

private theorem diag_outer (b : Tm S .imp (A :: Γ) (.sum (.sum B A) A)) :
    RegionEq ((diagStep b).lren (Ren.contr [A]))
      (bindR (quote (.case b (.var .z) (.inr (.var .z)))) (route B A)) := by
  rw [diagStep, bind_lren, branch_lren, quote_case, bind_assoc, bind_branch]
  apply bind_congr (.refl _ (quote_paper b))
  apply branch_congr
  · rw [quote, ret_bind, wk_var]
    exact .refl _ (route_paper _ _)
  · have e := inject_right (jump (L := [A, B]) (.s .z)) (jump .z) (Γ := A :: Γ) trivial trivial
    simp only [quote, ret_bind]
    simp only [ret, Rgn.subst₁, Rgn.subst, Tm.subst, Subst.cons, Tm.up]
    exact e.symm

theorem quote_codiag (a : Tm S .imp Γ A) (b : Tm S .imp (A :: Γ) (.sum (.sum B A) A)) :
    RegionEq (quote (iter a (iter (var .z) b.wk₁)))
      (quote (iter a (.case b (var .z) (.inr (var .z))))) := by
  rw [quote_iter, diag_inner]
  have hs : IsPaper (diagStep b) :=
    bind_paper (quote_paper b) (branch_paper ((route_paper _ _).lren _) trivial)
  exact (loop_diagonal _ _ (quote_paper a) hs).trans
    (loop_congr (.refl _ (quote_paper a)) (diag_outer b))

private theorem change_input (v : Tm S .pure (A :: Γ) C)
    (b : Tm S .imp (C :: Γ) (.sum B C)) :
    RegionEq (bindR (quote (b.substTop v)) (route B C))
      (((bindR (quote b) (route B C)).ren Ren.wk.lift).subst₁ v) := by
  rw [substTop_eq, bind_ren, route_ren, Rgn.subst₁, bind_subst, route_subst]
  refine bind_congr ?_ (.refl _ (route_paper _ _))
  simpa only [Tm.subst₁, Tm.wk₁, quote_ren] using quote_subst b.wk₁ ((Subst.id _).cons v)

private theorem change_output (v : Tm S .pure (A :: Γ) C)
    (b : Tm S .imp (A :: Γ) (.sum B A)) :
    RegionEq (bindR (quote (.case b (.inl (.var .z)) (.inr v.up.wk₁))) (route B C))
      ((bindR (quote b) (route B A)).lsubst (LSubst.ext [C] (single (.br .z v.wk₁)))) := by
  rw [quote_case, bind_assoc, bind_branch, bind_lsubst, route_lsubst]
  apply bind_congr (.refl _ (quote_paper b))
  apply branch_congr
  · have e := inject_left (jump (L := [C, B]) (.s .z)) (jump .z) (Γ := A :: Γ) trivial trivial
    simp only [quote, ret_bind]
    simp only [ret, Rgn.subst₁, Rgn.subst, Tm.subst, Subst.cons, Tm.up]
    exact e
  · rw [quote, bind_assoc]
    have e := inject_right (jump (L := [C, B]) (.s .z)) (jump .z)
      (Γ := A :: A :: Γ) trivial trivial
    have hv : RegionEq (quote (v.up (ε := .imp)).wk₁) (ret (v.wk₁ (C := A))) := by
      rw [Tm.wk₁, quote_ren, quote_up]
      exact (quote_pure v).ren _
    refine (bind_congr hv e).trans ?_
    rw [ret_bind]
    simp only [jump, Rgn.subst₁, Rgn.subst, Tm.subst, Subst.cons, Tm.up_pure]
    exact .refl _ trivial

/-- Uniformity in λ_iter translates with its premise quoted recursively.
The state map is a value, exactly as required by lexical uniformity. -/
theorem quote_uniform (a : Tm S .imp Γ A) (v : Tm S .pure (A :: Γ) C)
    (b : Tm S .imp (A :: Γ) (.sum B A)) (c : Tm S .imp (C :: Γ) (.sum B C))
    (h : RegionEq (quote (.case b (.inl (.var .z)) (.inr v.up.wk₁))) (quote (c.substTop v))) :
    RegionEq (quote (iter a b)) (quote (iter (Tm.let_ a v.up) c)) := by
  have e := (change_input v c).symm.trans
    ((bind_congr h.symm (.refl _ (route_paper B C))).trans (change_output v b))
  have hc := bind_paper (quote_paper c) (route_paper B C)
  have hb := bind_paper (quote_paper b) (route_paper B A)
  have u := loop_uniform v _ _ _ hc hb (quote_paper a) e
  simp only [quote, quote_up]
  exact u.symm.trans (loop_congr (bind_congr (.refl _ (quote_paper a)) (quote_pure v).symm)
    (.refl _ hc))

end SSA.LexicalReflection.Proofs
