module

public import Silmaril.SSA.BaseStructure.Read.Defs

/-!
# A necessary condition on the domain of a heap

Neel Krishnaswami, *ssa-v2*, `notes/lab-assertions-theory.md` §1.6.
This base proof adapts Silmaril's concurrent `StoupRead` argument.
See `NOTICES/KrishnaswamiSSA` and `docs/projects/compilers/ssa-base-structure.md`.
-/

public section

namespace SSA.BaseStructure.Read.Proofs

open Nom Ref SepAlg
open scoped Pointwise ProdAlg
open Silmaril.SSA.StoupRead (someZero Arg)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]
variable {Γ Δ : Ctx Std.sig} {l k : Std.sig.LTy} {P : Std.sig.CTy}
variable {𝓔 : EffAlg (Std.model 𝔸)}

private theorem mono (t : RTm (Std.model 𝔸) Γ l P) {D E : Finset 𝔸}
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

theorem admits_ren (t : RTm (Std.model 𝔸) Γ l P) (ρ : Ren Γ Δ)
    (δ : (Std.model 𝔸).env Δ) (x : Arg 𝔸 P) (D : Finset 𝔸) :
    Admits (t.ren ρ) δ x D ↔ Admits t ((Std.model 𝔸).renEnv ρ δ) x D := by
  induction t generalizing Δ D <;> try rfl
  case lam ih => simp only [RTm.ren, Admits, ih, (Std.model 𝔸).renEnv_lift ρ δ]
  case app ih => simp only [RTm.ren, Admits, ih, Model.val_ren]
  case op f _ _ ih =>
    cases f <;> try rfl
    simp only [RTm.ren, Admits, ih, (Std.model 𝔸).renEnv_lift ρ δ, Model.val_ren]
  case observe ih =>
    simp only [RTm.ren, Admits, ih, Assn.ren, Assn.map, (Std.model 𝔸).renEnv_lift ρ δ]

theorem admits_wk (t : RTm (Std.model 𝔸) Γ l P) {B : Std.sig.Ty}
    (γ : (Std.model 𝔸).env Γ) (b : (Std.model 𝔸).ty B) (x : Arg 𝔸 P) (D : Finset 𝔸) :
    Admits (t.wk (A := B)) (γ, b) x D ↔ Admits t γ x D := by
  rw [RTm.wk, admits_ren, Model.renEnv_wk]

omit [Infinite 𝔸] in
private theorem grows {a b c : Heap 𝔸} (h : Join a b c) :
    a.dom ⊆ c.dom := by
  rw [Heap.join_dom h]
  exact Finset.subset_union_left

private theorem op_bound {f : Std.SEOp} {v : Tm Std.sig .pure Γ (Std.sig.esrc f)}
    {e : Tm Std.sig .pure Γ ((Std.specs 𝔸).sp f).G} {F : Assn (Std.model 𝔸) Γ}
    {r : RTm (Std.model 𝔸) (Std.sig.etrg f :: Γ) l .reg}
    (ih : RegBound r ((((Std.specs 𝔸).sp f).postAt v e).star F.wk)) :
    RegBound (.op f v r) ((((Std.specs 𝔸).sp f).preAt v e).star F) := by
  cases f <;> try exact fun _ _ _ => trivial
  rintro γ w ⟨p, q, hp, hq, j⟩
  have eq : p = Heap.single ((Std.model 𝔸).val v γ) ((Std.model 𝔸).val e γ) := hp
  refine ⟨grows j ?_, (Std.model 𝔸).val e γ, ih _ w ⟨p, q, ⟨rfl, eq⟩, hq, j⟩⟩
  rw [eq]
  exact Finset.mem_singleton_self _

private theorem observe_bound {A : Std.sig.Ty} {P : Assn (Std.model 𝔸) (A :: Γ)}
    {F : Assn (Std.model 𝔸) Γ} {r : RTm (Std.model 𝔸) (A :: Γ) l .reg}
    {e : Tm Std.sig .pure Γ A}
    (ih : RegBound r (((P.subst e).star F).wk.and (Assn.eqTop e))) :
    RegBound (.observe A P r) ((P.subst e).star F) := by
  rintro γ w ⟨p, q, hp, hq, j⟩
  let x := (Std.model 𝔸).val e γ
  refine ⟨x, p, q.dom, hp, j.1, (Heap.join_dom j).symm.subset, ?_⟩
  intro u hu hd
  exact ih (γ, x) (Heap.union u q) ⟨⟨u, q, hu, hq, hd, rfl⟩, rfl⟩

private theorem app_bound {A : Std.sig.Ty} {Q : Assn (Std.model 𝔸) (A :: Γ)}
    {t : RTm (Std.model 𝔸) Γ l (.lab (.arr A))} {φ : Fx}
    (ih : LabBound t (.arr A Q φ)) (v : Tm Std.sig .pure Γ A) :
    RegBound (.app t v) (Q.subst v) := by
  intro γ w hw
  change Admits t γ ((Std.model 𝔸).val v γ) w.dom
  exact ih γ _ w hw

private theorem frame_r {r : RTm (Std.model 𝔸) Γ l .reg} {Q F : Assn (Std.model 𝔸) Γ}
    (h : RegBound r Q) : RegBound r (Q.star F) := by
  rintro γ w ⟨p, _, hp, _, j⟩
  exact mono _ (grows j) _ _ (h γ p hp)

private theorem frame_l {t : RTm (Std.model 𝔸) Γ l (.lab k)} {M : LTyR (Std.model 𝔸) Γ k}
    {F : Assn (Std.model 𝔸) Γ} (h : LabBound t M) : LabBound t (M.star F) := by
  intro γ a w hw
  rw [LTyR.at_star] at hw
  obtain ⟨p, _, hp, _, j⟩ := hw
  exact mono _ (grows j) _ _ (h γ a p hp)

private theorem exists_r {r : RTm (Std.model 𝔸) Γ l .reg} {A : Std.sig.Ty}
    {Q : Assn (Std.model 𝔸) (A :: Γ)} (h : RegBound r.wk Q) : RegBound r Q.ex := by
  rintro γ w ⟨b, hb⟩
  exact (admits_wk r γ b () _).mp (h (γ, b) w hb)

private theorem change_fx {t : RTm (Std.model 𝔸) Γ l (.lab k)} {M N : LTyR (Std.model 𝔸) Γ k}
    (he : M.set Fx.none = N.set Fx.none) (h : LabBound t M) : LabBound t N := by
  intro γ a w hw
  rw [← LTyR.at_eq_of_set_eq he] at hw
  exact h γ a w hw

set_option maxHeartbeats 1200000 in
theorem necessary {j : Judg (Std.model 𝔸) 𝓔} (d : Der (Std.specs 𝔸) 𝓔 j) : Bound j := by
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
    exact (admits_wk t γ b a _).mp (h (γ, b) a w hb)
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
  case congOp f v v' e F r s he _ ih =>
    refine ⟨op_bound ih.1, ?_⟩
    have h := op_bound ih.2
    cases f <;> try exact fun _ _ _ => trivial
    intro γ w hw
    simp only [Admits, ← he γ]
    exact h γ w hw
  case ax h => exact h.elim
  case congLam h => exact ⟨fun γ a w hw => h.1 (γ, a) w hw, fun γ a w hw => h.2 (γ, a) w hw⟩
  case congApp he h =>
    refine ⟨app_bound h.1 _, fun γ w hw => ?_⟩
    simp only [Admits, ← he γ]
    exact h.2 γ _ w hw
  case ghostAssnObserve eq _ ih =>
    cases Assn.ext eq
    exact ⟨ih, ih⟩
  case symmReg h => exact ⟨h.2, h.1⟩
  case symmLab h => exact ⟨h.2, h.1⟩
  case transReg h g => exact ⟨h.1, g.2⟩
  case transLab h g => exact ⟨h.1, g.2⟩
  case conseqEq he h => exact ⟨fun γ w hw => h.1 γ w (he γ hw), fun γ w hw => h.2 γ w (he γ hw)⟩
  case orEq h g => exact ⟨fun γ w hw => hw.elim (h.1 γ w) (g.1 γ w), fun γ w hw => hw.elim (h.2 γ w) (g.2 γ w)⟩
  case exEq h => exact ⟨exists_r h.1, exists_r h.2⟩
  case botEq => exact ⟨fun _ _ h => h.elim, fun _ _ h => h.elim⟩
  case frameEq h => exact ⟨frame_r h.1, frame_r h.2⟩
  case frameEqLab h => exact ⟨frame_l h.1, frame_l h.2⟩
  case subEq he h =>
    exact ⟨fun γ a w hw => h.1 γ a w (he.sound.1 γ a hw), fun γ a w hw => h.2 γ a w (he.sound.1 γ a hw)⟩
  case effEqLab he h => exact ⟨change_fx he h.1, change_fx he h.2⟩
  case fixUnique h => exact ⟨h.1, fun _ _ _ _ => trivial⟩
  all_goals try apply And.intro
  all_goals first | assumption | exact fun _ _ _ => trivial | exact fun _ _ _ _ => trivial

end SSA.BaseStructure.Read.Proofs
