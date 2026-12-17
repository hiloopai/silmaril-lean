module

public import Silmaril.SSA.LoopObservation.Defs

/-! Extend the idea of Silmaril's StoupRead bound to loops and arbitrary
worlds in Neel Krishnaswami's designated calculus. -/

public section

namespace SSA.LoopRetraction.Observation.Proofs

open Designated Designated.Ref SepAlg
open scoped ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {I : Interpretation A B W} {T : ThrModel I N}
  {Γ Δ : Ctx S} {ξ : Comp Γ} {ζ : Comp Δ} {l k m : S.LTy} {P : S.CTy}
  {E : CEffAlg T} {Ax : CAx T} {Sg : Specified.Ref.OpSpecs T}

private theorem mono (t : CTm T Γ ξ l P) {p f w : W} (j : Join p f w) (γ : I.env Γ) (a : Arg I P) :
    Admits t γ a p → Admits t γ a w := by
  induction t <;> try exact fun _ => trivial
  case lam ih => exact ih _ _
  case app ih => exact ih _ _
  case fix ih => exact ih _ _
  case observe =>
    rintro ⟨x, q, r, v, g, hq, hr, hg, go⟩
    obtain ⟨gf, _, hgf⟩ := join_assoc hg j
    exact ⟨x, q, r, v, gf, hq, hr, hgf, go⟩

private theorem ren (t : CTm T Γ ξ l P) (ρ : MRen ξ ζ) (δ : I.env Δ) (a : Arg I P) (w : W) :
    Admits (t.ren ρ) δ a w ↔ Admits t (I.renEnv ρ.all δ) a w := by
  induction t generalizing Δ w <;> try rfl
  case lam ih => simp only [CTm.ren, Admits, ih, MRen.liftC, I.renEnv_lift]
  case app ih => simp only [CTm.ren, Admits, ih, Tm.lg_ren, I.val_ren]
  case fix ih => exact ih _ _ _ _
  case observe ih => simp only [CTm.ren, Admits, ih, MRen.liftG, Assn.ren, Assn.map, I.renEnv_lift]

private theorem wkG (t : CTm T Γ ξ l P) {V : S.Ty} (γ : I.env Γ) (x : I.ty V) (a : Arg I P) (w : W) :
    Admits (t.wkG (A := V)) (γ,x) a w ↔ Admits t γ a w := by
  rw [CTm.wkG, ren, MRen.wkG, I.renEnv_wk]

/-- Both uniformity rules supply the right-hand side of the square.
For this test substituting the body is exactly as good as substituting
its loop, including underneath an arbitrary prefix. -/
theorem first_round (h : CTm T Γ ξ m P) (s : CTm T Γ ξ l (.lab k))
    (t : CTm T Γ ξ (.prod k m) (.lab m)) (γ : I.env Γ) (a : Arg I P) (w : W) :
    Admits (h.ssubst (.fix s t)) γ a w ↔ Admits (h.ssubst t) γ a w := by
  induction h generalizing w <;> try rfl
  case lam ih => exact ih s.wk t.wk _ _ _
  case app ih => exact ih s t _ _ _
  case observe ih => simp only [CTm.ssubst, Admits, CTm.wkG, CTm.ren, ih]

private theorem observe_bound {V : S.Ty} {Q : Assn I (V :: Γ)}
    {F : CAssn T Γ} {r : CTm T (V :: Γ) ξ.g l .reg} {e : Tm S .pure Γ V}
    (ih : RegBound r (((liftA T (Q.subst e)).star F).wk.and (Assn.eqTop e))) :
    RegBound (.observe V Q r) ((liftA T (Q.subst e)).star F) := by
  rintro γ w ⟨p, q, hp, hq, j⟩
  let x := I.val e γ
  refine ⟨x, p.1.1, q.1.1, w.1.1, emp, hp.1, j.1.1, join_emp _, ?_⟩
  intro u hu v hv
  let p' : LPart A W T.Fml := ((u, p.1.2), p.2)
  let w' : LPart A W T.Fml := ((v, w.1.2), w.2)
  have j' : Join p' q w' := ⟨⟨hv, j.1.2⟩, j.2⟩
  exact ih (γ,x) w' ⟨⟨p', q, ⟨hu, hp.2⟩, hq, j'⟩, (T.val_eq e γ).symm⟩

private theorem app_bound {V : S.Ty} {Q : CAssn T (V :: Γ)}
    {t : CTm T Γ ξ l (.lab (.arr V))} {φ : Fx}
    (ih : LabBound t (.arr V Q φ)) (v : Tm S .pure ξ.ctx V) :
    RegBound (.app t v) (Q.subst v.lg) := by
  intro γ w hw
  change Admits t γ (I.val v.lg γ) w.1.1
  rw [← T.val_eq]
  exact ih γ _ w hw

private theorem frame_r {r : CTm T Γ ξ l .reg} {Q F : CAssn T Γ}
    (h : RegBound r Q) : RegBound r (Q.star F) := by
  rintro γ w ⟨p, _, hp, _, j⟩
  exact mono _ j.1.1 _ _ (h γ p hp)

private theorem frame_l {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    {F : CAssn T Γ} (h : LabBound t M) : LabBound t (M.star F) := by
  intro γ a w hw
  rw [LTyR.at_star] at hw
  obtain ⟨p, _, hp, _, j⟩ := hw
  exact mono _ j.1.1 _ _ (h γ a p hp)

private theorem exists_r {r : CTm T Γ ξ l .reg} {V : S.Ty}
    {Q : CAssn T (V :: Γ)} (h : RegBound r.wkG Q) : RegBound r Q.ex := by
  rintro γ w ⟨b, hb⟩
  exact (wkG r γ b () _).mp (h (γ,b) w hb)

private theorem exists_l {t : CTm T Γ ξ l (.lab k)} {V : S.Ty}
    {M : LTyR T.parts (V :: Γ) k} (h : LabBound t.wkG M) : LabBound t M.ex := by
  intro γ a w hw
  rw [LTyR.at_ex] at hw
  obtain ⟨b, hb⟩ := hw
  exact (wkG t γ b a _).mp (h (γ,b) a w hb)

private theorem meet_l {t : CTm T Γ ξ l (.lab k)} {M M' : LTyR T.parts Γ k}
    (h : LabBound t M) (g : LabBound t M') : LabBound t (M.meet M') := by
  intro γ a w hw
  rw [LTyR.at_meet] at hw
  exact hw.elim (h γ a w) (g γ a w)

private theorem change_fx {t : CTm T Γ ξ l (.lab k)} {M M' : LTyR T.parts Γ k}
    (he : M.set Fx.none = M'.set Fx.none) (h : LabBound t M) : LabBound t M' := by
  intro γ a w hw
  rw [← LTyR.at_eq_of_set_eq he] at hw
  exact h γ a w hw

private theorem uniform {h : CTm T Γ ξ m (.lab k)} {L : LTyR T.parts Γ k}
    {n : S.LTy} {s : CTm T Γ ξ l (.lab n)} {t : CTm T Γ ξ (.prod n m) (.lab m)}
    (ih : LabBound (h.ssubst t) L) : LabBound (h.ssubst (.fix s t)) L :=
  fun γ a w hw => (first_round h s t γ a w.1.1).mpr (ih γ a w hw)

set_option maxHeartbeats 1800000 in
theorem necessary {j : CJudg T E} (d : Lockset.Ref.CDer Sg E Ax j) : Bound j := by
  induction d
  all_goals try assumption
  case app _ _ ih => exact app_bound ih _
  case lam ih => exact fun γ a w hw => ih (γ, a) w hw
  case fixTotal ih => exact exists_l ih
  case subLab h ih => exact fun γ a w hw => ih γ a w (h.sound.1 γ a hw)
  case meet h g => exact meet_l h g
  case frameLab h => exact frame_l h
  case exLab h => exact exists_l h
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
    exact mono _ j.1.1 _ _ (h γ p hp.1)
  case exReg h => exact exists_r h
  case observe ih => exact observe_bound ih
  case congObserve ih => exact ⟨observe_bound ih.1, observe_bound ih.2⟩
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
  case eqOr h g => exact ⟨fun γ w hw => hw.elim (h.1 γ w) (g.1 γ w),
    fun γ w hw => hw.elim (h.2 γ w) (g.2 γ w)⟩
  case eqEx h => exact ⟨exists_r h.1, exists_r h.2⟩
  case eqBot => exact ⟨fun _ _ h => h.elim, fun _ _ h => h.elim⟩
  case eqFrameReg h => exact ⟨frame_r h.1, frame_r h.2⟩
  case eqFrameLab h => exact ⟨frame_l h.1, frame_l h.2⟩
  case eqSubLab he h =>
    exact ⟨fun γ a w hw => h.1 γ a w (he.sound.1 γ a hw), fun γ a w hw => h.2 γ a w (he.sound.1 γ a hw)⟩
  case effLab he h => exact ⟨change_fx he h.1, change_fx he h.2⟩
  case eqMeet h g => exact ⟨meet_l h.1 g.1, meet_l h.2 g.2⟩
  case eqExLab h => exact ⟨exists_l h.1, exists_l h.2⟩
  case fixUnique ht h => exact ⟨h.1, exists_l ht⟩
  case fixUnif ht _ _ h => exact ⟨ht, uniform h.2⟩
  case fixUnifN ht _ _ h => exact ⟨ht, uniform h.2⟩
  all_goals try apply And.intro
  all_goals first | assumption | exact fun _ _ _ => trivial | exact fun _ _ _ _ => trivial

end SSA.LoopRetraction.Observation.Proofs
