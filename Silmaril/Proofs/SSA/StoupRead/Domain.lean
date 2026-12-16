module

public import Silmaril.SSA.StoupRead.Defs

/-! # Necessary conditions on read and observation domains

The induction over the four judgment forms follows Silmaril's
RefinedConcurrent read bound, using Neel Krishnaswami's standard specs.
-/

public section

namespace Silmaril.SSA.StoupRead.Proofs

open _root_.SSA Nom Ref SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]
variable {Γ Δ : Ctx Std.sig} {l k : Std.sig.LTy} {P : Std.sig.CTy}
variable {𝓔 : CEffAlg (Std.thr 𝔸)} {Ax : CAx (Std.thr 𝔸)}

private theorem mono (t : CTm (Std.thr 𝔸) Γ l P) {D E : Finset 𝔸}
    (h : D ⊆ E) (γ : (Std.model 𝔸).env Γ) (x : Arg 𝔸 P) :
    Admits t γ x D → Admits t γ x E := by
  induction t <;> try exact fun _ => trivial
  case lam ih => exact ih _ _
  case app ih => exact ih _ _
  case op f _ _ ih =>
    cases f <;> try exact fun _ => trivial
    rintro ⟨hv, b, hb⟩
    exact ⟨h hv, b, ih _ _ hb⟩
  case observe =>
    rintro ⟨a, p, F, hp, hd, he, hr⟩
    exact ⟨a, p, F, hp, hd, he.trans h, hr⟩

theorem admits_ren (t : CTm (Std.thr 𝔸) Γ l P) (ρ : Ren Γ Δ)
    (δ : (Std.model 𝔸).env Δ) (x : Arg 𝔸 P) (D : Finset 𝔸) :
    Admits (t.ren ρ) δ x D ↔ Admits t ((Std.model 𝔸).renEnv ρ δ) x D := by
  induction t generalizing Δ D <;> try rfl
  case lam ih => simp only [CTm.ren, Admits, ih, (Std.model 𝔸).renEnv_lift ρ δ]
  case app ih => simp only [CTm.ren, Admits, ih, Model.val_ren]
  case op f _ _ ih =>
    cases f <;> try rfl
    simp only [CTm.ren, Admits, ih, (Std.model 𝔸).renEnv_lift ρ δ, Model.val_ren]
  case observe ih =>
    simp only [CTm.ren, Admits, ih, Assn.ren, Assn.map, (Std.model 𝔸).renEnv_lift ρ δ]

theorem admits_wk (t : CTm (Std.thr 𝔸) Γ l P) {B : Std.sig.Ty}
    (γ : (Std.model 𝔸).env Γ) (b : (Std.model 𝔸).ty B) (x : Arg 𝔸 P) (D : Finset 𝔸) :
    Admits (t.wk (A := B)) (γ,b) x D ↔ Admits t γ x D := by
  rw [CTm.wk, admits_ren, Model.renEnv_wk]

private theorem grows {a b c : LPart 𝔸 (Heap 𝔸) (Std.Fml 𝔸)} (h : Join a b c) :
    a.1.1.dom ⊆ c.1.1.dom := by
  rw [Heap.join_dom h.1.1]
  exact Finset.subset_union_left

private theorem op_bound {f : Std.SEOp} {v : Tm Std.sig .pure Γ (Std.sig.esrc f)}
    {e : Tm Std.sig .pure Γ ((Std.specs 𝔸).sp f).G} {F : CAssn (Std.thr 𝔸) Γ}
    {r : CTm (Std.thr 𝔸) (Std.sig.etrg f :: Γ) l .reg}
    (ih : RegBound r ((liftA (Std.thr 𝔸) (((Std.specs 𝔸).sp f).postAt v e)).star F.wk)) :
    RegBound (.op f v r) ((liftA (Std.thr 𝔸) (((Std.specs 𝔸).sp f).preAt v e)).star F) := by
  cases f <;> try exact fun _ _ _ => trivial
  rintro γ w ⟨p, q, hp, hq, j⟩
  have eq : p.1.1 = Heap.single ((Std.model 𝔸).val v γ) ((Std.model 𝔸).val e γ) := hp.1
  refine ⟨grows j ?_, (Std.model 𝔸).val e γ, ih _ w ⟨p, q, ⟨⟨rfl, eq⟩, hp.2⟩, hq, j⟩⟩
  rw [eq]
  exact Finset.mem_singleton_self _

private theorem observe_bound {A : Std.sig.Ty} {P : Assn (Std.model 𝔸) (A :: Γ)}
    {F : CAssn (Std.thr 𝔸) Γ} {r : CTm (Std.thr 𝔸) (A :: Γ) l .reg}
    {e : Tm Std.sig .pure Γ A}
    (ih : RegBound r (((liftA (Std.thr 𝔸) (P.subst e)).star F).wk.and (Assn.eqTop e))) :
    RegBound (.observe A P r) ((liftA (Std.thr 𝔸) (P.subst e)).star F) := by
  rintro γ w ⟨p, q, hp, hq, j⟩
  let x := (Std.model 𝔸).val e γ
  refine ⟨x, p.1.1, q.1.1.dom, hp.1, j.1.1.1, (Heap.join_dom j.1.1).symm.subset, ?_⟩
  intro u hu hd
  let p' : LPart 𝔸 (Heap 𝔸) (Std.Fml 𝔸) := ((u, p.1.2), p.2)
  let w' : LPart 𝔸 (Heap 𝔸) (Std.Fml 𝔸) := ((Heap.union u q.1.1, w.1.2), w.2)
  have j' : Join p' q w' := ⟨⟨⟨hd, rfl⟩, j.1.2⟩, j.2⟩
  exact ih (γ,x) w' ⟨⟨p', q, ⟨hu, hp.2⟩, hq, j'⟩, ((Std.thr 𝔸).val_eq e γ).symm⟩

private theorem app_bound {A : Std.sig.Ty} {Q : CAssn (Std.thr 𝔸) (A :: Γ)}
    {t : CTm (Std.thr 𝔸) Γ l (.lab (.arr A))} {φ : Fx}
    (ih : LabBound t (.arr A Q φ)) (v : Tm Std.sig .pure Γ A) :
    RegBound (.app t v) (Q.subst v) := by
  intro γ w hw
  change Admits t γ ((Std.model 𝔸).val v γ) w.1.1.dom
  rw [← (Std.thr 𝔸).val_eq]
  exact ih γ _ w hw

private theorem frame_r {r : CTm (Std.thr 𝔸) Γ l .reg} {Q F : CAssn (Std.thr 𝔸) Γ}
    (h : RegBound r Q) : RegBound r (Q.star F) := by
  rintro γ w ⟨p, _, hp, _, j⟩
  exact mono _ (grows j) _ _ (h γ p hp)

private theorem frame_l {t : CTm (Std.thr 𝔸) Γ l (.lab k)} {M : LTyR (Std.thr 𝔸).parts Γ k}
    {F : CAssn (Std.thr 𝔸) Γ} (h : LabBound t M) : LabBound t (M.star F) := by
  intro γ a w hw
  rw [LTyR.at_star] at hw
  obtain ⟨p, _, hp, _, j⟩ := hw
  exact mono _ (grows j) _ _ (h γ a p hp)

private theorem exists_r {r : CTm (Std.thr 𝔸) Γ l .reg} {A : Std.sig.Ty}
    {Q : CAssn (Std.thr 𝔸) (A :: Γ)} (h : RegBound r.wk Q) : RegBound r Q.ex := by
  rintro γ w ⟨b, hb⟩
  exact (admits_wk r γ b () _).mp (h (γ,b) w hb)

private theorem change_fx {t : CTm (Std.thr 𝔸) Γ l (.lab k)} {M N : LTyR (Std.thr 𝔸).parts Γ k}
    (he : M.set Fx.none = N.set Fx.none) (h : LabBound t M) : LabBound t N := by
  intro γ a w hw
  rw [← LTyR.at_eq_of_set_eq he] at hw
  exact h γ a w hw

set_option maxHeartbeats 1200000 in
theorem necessary {j : CJudg (Std.thr 𝔸) 𝓔} (d : CDer (Std.specs 𝔸) 𝓔 Ax j) : Bound j := by
  induction d
  all_goals try assumption
  case app _ _ ih => exact app_bound ih _
  case lam ih => exact fun γ a w hw => ih (γ, a) w hw
  case subLab h ih => exact fun γ a w hw => ih γ a w (h.sound.1 γ a hw)
  case meet h g =>
    intro γ a w hw
    rw [LTyR.at_meet] at hw
    exact hw.elim (h γ a w) (g γ a w)
  case frameLab h => exact frame_l h
  case exLab t _ h =>
    intro γ a w hw
    rw [LTyR.at_ex] at hw
    obtain ⟨b, hb⟩ := hw
    exact (admits_wk t γ b a _).mp (h (γ,b) a w hb)
  case thenLab h =>
    intro γ a w hw
    rw [LTyR.at_seq] at hw
    exact h γ a w hw
  case eqEffectLab _ he _ _ h _ _ => exact change_fx he h
  case bot => exact fun _ _ h => h.elim
  case conseq hp h => exact fun γ w hw => h γ w (hp γ hw)
  case or h g => exact fun γ w hw => hw.elim (h γ w) (g γ w)
  case frameReg h => exact frame_r h
  case roInv h =>
    rintro γ w ⟨p, _, hp, _, j⟩
    exact mono _ (grows j) _ _ (h γ p hp.1)
  case exReg h => exact exists_r h
  case opFresh f v e F r ε hf _ ih =>
    cases f <;> try exact fun _ _ _ => trivial
    cases hf
  case observe ih => exact observe_bound ih
  case congObserve ih => exact ⟨observe_bound ih.1, observe_bound ih.2⟩
  case op ih => exact op_bound ih
  case congOp ih => exact ⟨op_bound ih.1, op_bound ih.2⟩
  case congOpFresh f v e F r s hf _ ih =>
    cases f <;> try exact ⟨fun _ _ _ => trivial, fun _ _ _ => trivial⟩
    cases hf
  case congLam h => exact ⟨fun γ a w hw => h.1 (γ, a) w hw, fun γ a w hw => h.2 (γ, a) w hw⟩
  case congApp h => exact ⟨app_bound h.1 _, app_bound h.2 _⟩
  case ghostAssnObserve eq _ ih =>
    cases Assn.ext eq
    exact ⟨ih, ih⟩
  case symmReg h => exact ⟨h.2, h.1⟩
  case symmLab h => exact ⟨h.2, h.1⟩
  case transReg h g => exact ⟨h.1, g.2⟩
  case transLab h g => exact ⟨h.1, g.2⟩
  case eqConseq he h => exact ⟨fun γ w hw => h.1 γ w (he γ hw), fun γ w hw => h.2 γ w (he γ hw)⟩
  case eqOr h g => exact ⟨fun γ w hw => hw.elim (h.1 γ w) (g.1 γ w), fun γ w hw => hw.elim (h.2 γ w) (g.2 γ w)⟩
  case eqEx h => exact ⟨exists_r h.1, exists_r h.2⟩
  case eqBot => exact ⟨fun _ _ h => h.elim, fun _ _ h => h.elim⟩
  case eqFrameReg h => exact ⟨frame_r h.1, frame_r h.2⟩
  case eqFrameLab h => exact ⟨frame_l h.1, frame_l h.2⟩
  case eqSubLab he h =>
    exact ⟨fun γ a w hw => h.1 γ a w (he.sound.1 γ a hw), fun γ a w hw => h.2 γ a w (he.sound.1 γ a hw)⟩
  case effLab he h => exact ⟨change_fx he h.1, change_fx he h.2⟩
  case fixUnique h => exact ⟨h.1, fun _ _ _ _ => trivial⟩
  all_goals try apply And.intro
  all_goals first | assumption | exact fun _ _ _ => trivial | exact fun _ _ _ _ => trivial

end Silmaril.SSA.StoupRead.Proofs
