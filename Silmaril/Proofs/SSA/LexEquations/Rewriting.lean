module

public import Silmaril.SSA.LexEquations.Rewriting.Defs

/-! New proofs of the indexed-model instances of semantic rewriting. -/

public section

namespace SSA.LexEquations.Proofs

universe u v w

open CategoryTheory

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
  {S : Sig} {K : IndexedElgotFreyd.{w} V} {I : Interp S K}
  {Γ Δ Θ L N : Ctx S} {M : S.LTy} {A B : S.Ty} {ε e : Eff}
  {γ : Bounds Γ} {σ θ : Images γ Δ}

private theorem interp_promote (I : Interp S K) (v : Tm S ε Γ A) (h : ε = .pure ∨ e = .imp) :
    I.interp (promote v h) = I.interp v := by
  cases ε with
  | pure => simp only [promote, I.interp_up, I.interp_pure]
  | imp =>
    cases e with
    | imp => rfl
    | pure => cases h <;> contradiction

theorem denote_lift (h : Images.DenoteEq I σ θ) :
    Images.DenoteEq I (σ.lift (A := A)) θ.lift := by
  intro B x
  cases x with
  | z => rfl
  | s x =>
    change I.interp (σ x).wk = I.interp (θ x).wk
    rw [Tm.wk, Tm.wk, I.interp_ren, I.interp_ren, h x]

theorem denote_term (h : Images.DenoteEq I σ θ) (a : Tm S ε Γ A) (ha : Scoped γ a) :
    I.interp (σ.term a ha) = I.interp (θ.term a ha) := by
  induction a generalizing Δ with
  | var x =>
    exact (interp_promote I (σ x) ha).trans ((h x).trans (interp_promote I (θ x) ha).symm)
  | unit => rfl
  | pop _ _ ih | eop _ _ ih | inl _ ih | inr _ ih | abort _ ih =>
    simp only [Images.term, Interp.interp, ih h ha]
  | let_ _ _ ih ik | iter _ _ ih ik =>
    simp only [Images.term, Interp.interp, ih h ha.1, ik (denote_lift h) ha.2]
  | pair _ _ ih ik =>
    simp only [Images.term, Interp.interp, ih h ha.1, ik h ha.2]
  | letpair _ _ ih ik =>
    simp only [Images.term, Interp.interp, ih h ha.1, ik (denote_lift (denote_lift h)) ha.2]
  | case _ _ _ ih il ir =>
    simp only [Images.term, Interp.interp, ih h ha.1, il (denote_lift h) ha.2.1, ir (denote_lift h) ha.2.2]

private theorem denote_rcd (N : Ctx S) (f g : ∀ ⦃A : S.Ty⦄, Var N A → Lbl S Γ M (.arr A))
    (h : ∀ ⦃A : S.Ty⦄ (x : Var N A), I.interpL (f x) = I.interpL (g x)) :
    I.interpL (LTm.rcd N f) = I.interpL (LTm.rcd N g) := by
  induction N with
  | nil => rfl
  | cons _ _ ih =>
    simp only [LTm.rcd, Interp.interpL, h .z, ih _ _ (fun _ x => h (.s x))]

private theorem denote_cat (N : Ctx S) (s : Lbl S Γ M (lty L)) (t u : Lbl S Γ M (lty N))
    (h : I.interpL t = I.interpL u) :
    I.interpL (LTm.cat N s t) = I.interpL (LTm.cat N s u) := by
  induction N with
  | nil => rfl
  | cons _ _ ih =>
    have e : I.interpL t.fst = I.interpL u.fst := by simp only [Interp.interpL, h]
    simp only [LTm.cat, Interp.interpL, ih _ _ e, h]

private theorem denote_br (I : Interp S K) (x : Var L A) (a : Tm S .pure Γ A) :
    I.interpL (Rgn.br x a).tr = K.bind (I.interp a)
      (I.interpL (Rgn.br x (.var .z) : Rgn S (A :: Γ) L).tr) := by
  have h := I.sound_lab (Rgn.let_beta a (.br x (.var .z)))
  simpa only [Rgn.subst₁, Rgn.subst, Tm.subst, Subst.cons, Tm.up_pure, Rgn.tr, I.interpL_C] using h.symm

private theorem denote_wh {r s : Rgn S Γ (N ++ L)} {W U : Blocks S Γ L N}
    (h : I.interpL r.tr = I.interpL s.tr)
    (hw : ∀ ⦃A : S.Ty⦄ (x : Var N A), I.interpL (W x).tr = I.interpL (U x).tr) :
    I.interpL (Rgn.wh N r W).tr = I.interpL (Rgn.wh N s U).tr := by
  have e : I.interpL (LTm.whBody N (fun _ x => (W x).tr)) =
      I.interpL (LTm.whBody N (fun _ x => (U x).tr)) := by
    apply denote_rcd
    intro A x
    simp only [Interp.interpL, hw x]
  have k : I.interpL (LTm.whFix N (fun _ x => (W x).tr)) =
      I.interpL (LTm.whFix N (fun _ x => (U x).tr)) := by
    simp only [LTm.whFix, Interp.interpL, e]
  simp only [Rgn.tr, Interp.interpL, h, denote_cat N .stoup _ _ k]

theorem denote_region (h : Images.DenoteEq I σ θ) (r : Rgn S Γ L) (hr : ScopedRegion γ r) :
    I.interpL (σ.region r hr).tr = I.interpL (θ.region r hr).tr := by
  induction r generalizing Δ with
  | br x a =>
    change I.interpL (Rgn.br x (σ.term a hr)).tr = I.interpL (Rgn.br x (θ.term a hr)).tr
    rw [denote_br I x (σ.term a hr), denote_br I x (θ.term a hr), denote_term h a hr]
  | let_ a _ ih =>
    simp only [Images.region, Rgn.tr, I.interpL_C, denote_term h a hr.1, ih (denote_lift h) hr.2]
  | letpair a _ ih =>
    simp only [Images.region, Rgn.tr, I.interpL_C, denote_term h a hr.1, Interp.interpL,
      I.interpL_ren, ih (denote_lift (denote_lift h)) hr.2]
  | case a _ _ il ir =>
    simp only [Images.region, Rgn.tr, I.interpL_C, denote_term h a hr.1, Interp.interpL,
      I.interpL_ren, il (denote_lift h) hr.2.1, ir (denote_lift h) hr.2.2]
  | wh _ _ _ ih iw =>
    exact denote_wh (ih h hr.1) (fun _ x => iw x (denote_lift h) (hr.2 x))

theorem denote_labels (h : Images.DenoteEq I σ θ) (τ : Rgn.LSubst S Γ L N)
    (ht : ∀ ⦃B : S.Ty⦄ (x : Var L B), ScopedRegion γ.lift (τ x)) :
    I.interpL (σ.labels τ ht).tr = I.interpL (θ.labels τ ht).tr := by
  apply denote_rcd
  intro A x
  exact denote_region (denote_lift h) (τ x) (ht x)

theorem denote_images (h : Images.DenoteEq I σ θ) : σ.denote I = θ.denote I := by
  induction Γ with
  | nil => rfl
  | cons A Γ ih =>
    have k := ih (γ := fun _ x => γ (.s x)) (σ := fun _ x => σ (.s x)) (θ := fun _ x => θ (.s x))
      (fun _ x => h (.s x))
    simp only [Images.denote, k, h .z]

end SSA.LexEquations.Proofs
