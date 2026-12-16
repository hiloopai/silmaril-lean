module

public import Silmaril.SSA.LexicalReflection.Quotation.Defs

public section

namespace SSA.LexicalReflection.Proofs

open Rgn LexEquations

variable {S : Sig} {Γ Δ K L : Ctx S} {A B C : S.Ty} {ε : Eff}

theorem bind_paper {r : Rgn S Γ [A]} {k : Rgn S (A :: Γ) L} (hr : IsPaper r) (hk : IsPaper k) :
    IsPaper (bindR r k) := by
  exact hr.lsubst (single k) fun _ x => match x with | .z => hk

theorem bind_congr {r s : Rgn S Γ [A]} {k l : Rgn S (A :: Γ) L}
    (h : RegionEq r s) (e : RegionEq k l) : RegionEq (bindR r k) (bindR s l) := by
  exact region_lsubst h (f := single k) (g := single l) fun _ x => match x with | .z => e

theorem bind_ret (r : Rgn S Γ [A]) : bindR r (ret (.var .z)) = r := by
  have e : single (ret (Γ := A :: Γ) (.var .z)) = LSubst.ofRen (Ren.id [A]) :=
    single_ext _ _ rfl
  rw [bindR, e, lsubst_ofRen, lren_id]

theorem ret_bind (v : Tm S .pure Γ A) (k : Rgn S (A :: Γ) L) :
    bindR (ret v) k = k.subst₁ v := by
  rfl

theorem single_wk (k : Rgn S (A :: Γ) L) :
    (single k).wk (B := B) = single (k.ren Ren.wk.lift) := by
  exact single_ext _ _ rfl

theorem bind_lsubst (r : Rgn S Γ [A]) (k : Rgn S (A :: Γ) K) (f : LSubst S Γ K L) :
    (bindR r k).lsubst f = bindR r (k.lsubst f.wk) := by
  rw [bindR, lsubst_comp, bindR]
  exact congrArg r.lsubst (single_ext _ _ rfl)

theorem bind_assoc (r : Rgn S Γ [A]) (k : Rgn S (A :: Γ) [B]) (l : Rgn S (B :: Γ) L) :
    bindR (bindR r k) l = bindR r (bindR k (l.ren Ren.wk.lift)) := by
  change (bindR r k).lsubst (single l) = _
  rw [bind_lsubst, single_wk]
  rfl

theorem bind_lren (r : Rgn S Γ [A]) (k : Rgn S (A :: Γ) K) (κ : Ren K L) :
    (bindR r k).lren κ = bindR r (k.lren κ) := by
  rw [bindR, lsubst_lren, bindR]
  exact congrArg r.lsubst (single_ext _ _ rfl)

theorem bind_ren (r : Rgn S Γ [A]) (k : Rgn S (A :: Γ) K) (ρ : Ren Γ Δ) :
    (bindR r k).ren ρ = bindR (r.ren ρ) (k.ren ρ.lift) := by
  rw [bindR, lsubst_ren, bindR]
  exact congrArg (r.ren ρ).lsubst (single_ext _ _ rfl)

theorem bind_subst (r : Rgn S Γ [A]) (k : Rgn S (A :: Γ) K) (σ : Subst Γ Δ) :
    (bindR r k).subst σ = bindR (r.subst σ) (k.subst σ.lift) := by
  rw [bindR, lsubst_subst, bindR]
  exact congrArg (r.subst σ).lsubst (single_ext _ _ rfl)

theorem loop_congr {r r' : Rgn S Γ [A]} {s s' : Rgn S (A :: Γ) (A :: L)}
    (h : RegionEq r r') (e : RegionEq s s') : RegionEq (loop r s) (loop r' s') := by
  exact .wh_congr (region_lren h _) fun _ x => match x with | .z => e

theorem loop_subst (r : Rgn S Γ [A]) (s : Rgn S (A :: Γ) (A :: L)) (σ : Subst Γ Δ) :
    (loop r s).subst σ = loop (r.subst σ) (s.subst σ.lift) := by
  simp only [loop, Rgn.subst, lren_subst]
  exact congrArg (wh [A] _) (single_ext _ _ rfl)

theorem loop_ren (r : Rgn S Γ [A]) (s : Rgn S (A :: Γ) (A :: L)) (ρ : Ren Γ Δ) :
    (loop r s).ren ρ = loop (r.ren ρ) (s.ren ρ.lift) := by
  simp only [loop, Rgn.ren, ren_lren]
  exact congrArg (wh [A] _) (single_ext _ _ rfl)

theorem route_paper (B A : S.Ty) : IsPaper (route (Γ := Γ) B A) := by
  exact ⟨Fragment.fits_up _ _, trivial, trivial⟩

theorem quote_paper (a : Tm S ε Γ A) : IsPaper (quote a) := by
  induction a with
  | var | unit => trivial
  | pop _ _ ih | inl _ ih | inr _ ih | abort _ ih => exact bind_paper ih trivial
  | eop _ _ ih => exact bind_paper ih ⟨⟨(by intro h; cases h), trivial⟩, trivial⟩
  | let_ _ _ ia ib => exact bind_paper ia ib
  | pair _ _ ia ib => exact bind_paper ia (bind_paper (ib.ren _) trivial)
  | letpair _ _ ia ib => exact bind_paper ia ⟨Fragment.fits_up _ _, ib.ren _⟩
  | case _ _ _ ia il ir => exact bind_paper ia ⟨Fragment.fits_up _ _, il.ren _, ir.ren _⟩
  | iter _ _ ia ib =>
    exact ⟨ia.lren _, fun _ x => match x with | .z => bind_paper ib (route_paper _ _)⟩

theorem quote_up (a : Tm S .pure Γ A) : quote (a.up (ε := ε)) = quote a := by
  fun_induction Tm.up (ε := ε) a <;> simp_all only [quote]

theorem quote_ren (a : Tm S ε Γ A) (ρ : Ren Γ Δ) :
    quote (a.ren ρ) = (quote a).ren ρ := by
  induction a generalizing Δ <;>
    simp_all only [Tm.ren, quote, bind_ren, loop_ren, ret, route, Rgn.ren, Rgn.ren_ren,
      ← Ren.lift_comp, Ren.wk_comp_lift, Ren.lift]

theorem bind_let (a : Tm S ε Γ A) (r : Rgn S (A :: Γ) [B]) (k : Rgn S (B :: Γ) L) :
    bindR (.let_ a r) k = .let_ a (bindR r (k.ren Ren.wk.lift)) := by
  simp only [bindR, lsubst, single_wk]

theorem bind_case (a : Tm S ε Γ (.sum A B)) (r : Rgn S (A :: Γ) [C])
    (s : Rgn S (B :: Γ) [C]) (k : Rgn S (C :: Γ) L) :
    bindR (.case a r s) k = .case a (bindR r (k.ren Ren.wk.lift)) (bindR s (k.ren Ren.wk.lift)) := by
  simp only [bindR, lsubst, single_wk]

theorem bind_letpair (a : Tm S ε Γ (.prod A B)) (r : Rgn S (B :: A :: Γ) [C])
    (k : Rgn S (C :: Γ) L) :
    bindR (.letpair a r) k = .letpair a (bindR r (k.ren (Ren.wk.comp Ren.wk).lift)) := by
  simp only [bindR, lsubst, single_wk, Rgn.ren_ren, ← Ren.lift_comp]

end SSA.LexicalReflection.Proofs
