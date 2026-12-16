module

public import Silmaril.Proofs.SSA.BasePreservation.Invariant.Probe

/-! The exit test through all four judgments of Krishnaswami's `Ref.Der`. -/

public section

namespace SSA.BasePreservation.Invariant.Proofs

open Nom Ref SSA.Std SepAlg
open scoped Pointwise ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k z : sig.LTy}
  {L L' : LTyR (model N) Γ l} {M M' : LTyR (model N) Γ k}
  {t : RTm (model N) Γ l (.lab k)} {r : RTm (model N) Γ l .reg}
  {γ : (model N).env Γ} {A : sig.Ty} {P F : Assn (model N) Γ}

private theorem more_wk {a : (model N).ty A} (h : More (L.wk (A := A)) (γ, a)) : More L γ := by
  simpa only [More, LTyR.at_wk] using h

private theorem more_frame (h : More L γ) (hf : emp ∈ F.sat γ) : More (L.star F) γ := by
  obtain ⟨x, u, hu, hn⟩ := h
  refine ⟨x, u, ?_, hn⟩
  rw [LTyR.at_star]
  exact ⟨u, emp, hu, hf, join_emp u⟩

private theorem more_sub (h : SubD L' L) (g : More L γ) : More L' γ := by
  obtain ⟨x, u, hu, hn⟩ := g
  exact ⟨x, u, h.sound.1 γ x hu, hn⟩

private theorem frame_r (ht : TypReg L r P) (h : RegTest L r P) :
    RegTest (L.star F) r (P.star F) := by
  rintro γ w ⟨p, q, hp, hq, hj⟩ d g
  obtain rfl := no_frame (ht γ) hp hj d
  obtain rfl := join_func hj (join_emp p)
  exact more_frame (h γ _ hp d g) hq

private theorem frame_l (ht : TypLab L t M) (h : LabTest L t M) :
    LabTest (L.star F) t (M.star F) := by
  intro γ a w hw d g
  rw [LTyR.at_star] at hw
  obtain ⟨p, q, hp, hq, hj⟩ := hw
  obtain rfl := no_frame (ht γ a) hp hj d
  obtain rfl := join_func hj (join_emp p)
  exact more_frame (h γ a _ hp d g) hq

private theorem exists_r {Q : Assn (model N) (A :: Γ)} (h : RegTest L.wk r.wk Q) :
    RegTest L r Q.ex := by
  rintro γ w ⟨a, ha⟩ d g
  have ih := h (γ, a) w ha
  rw [RTm.den_wk, probe_wk] at ih
  exact more_wk (ih d g)

private theorem bind_r {s : RTm (model N) Γ k .reg} (ht : LabTest L t M) (hs : TypReg M s P) :
    RegTest L (.slet t s) P := by
  intro γ w hw _ h
  obtain ⟨B, x, u, hx, hd, d, g⟩ := h (supp γ)
  exact ht γ x u (reached (hs γ) hw hx hd) d g

private theorem bind_l {s : RTm (model N) Γ k (.lab z)} {T : LTyR (model N) Γ z}
    (ht : LabTest L t M) (hs : TypLab M s T) : LabTest L (.slet t s) T := by
  intro γ a w hw _ h
  obtain ⟨B, x, u, hx, hd, d, g⟩ := h (supp γ)
  exact ht γ x u (reached (hs γ a) hw hx hd) d g

private theorem lam_test {s : RTm (model N) (A :: Γ) l .reg} {Q : Assn (model N) (A :: Γ)} {φ : Fx}
    (h : RegTest L.wk s Q) : LabTest L (.lam s) (.arr A Q φ) :=
  fun γ a w hw d g => more_wk (h (γ, a) w hw d g)

private theorem change_l (hl : L.set Fx.none = L'.set Fx.none) (hm : M.set Fx.none = M'.set Fx.none)
    (h : LabTest L t M) : LabTest L' t M' := by
  simpa only [LabTest, More, LTyR.at_eq_of_set_eq hl, LTyR.at_eq_of_set_eq hm] using h

private theorem untyped (h : ValidLab .part L t (M.set Fx.none)) : TypLab L t M := by
  simpa only [TypLab, LTyR.at_set] using h.typ

set_option maxHeartbeats 1600000 in
theorem necessary {E : EffAlg (model N)} {j : Judg (model N) E} (d : Der (specs N) E j) : Test j := by
  induction d
  all_goals try assumption
  case lam ih => exact lam_test ih
  case sletReg s ht _ => exact bind_r ht (ValidReg.typ (sound s))
  case sletLab s ht _ => exact bind_l ht (ValidLab.typ (sound s))
  case subLab sub h => exact fun γ a w hw => h γ a w (sub.sound.1 γ a hw)
  case narrowLab sub h => exact fun γ a w hw d g => more_sub sub (h γ a w hw d g)
  case meet h h' =>
    intro γ a w hw
    rw [LTyR.at_meet] at hw
    exact hw.elim (h γ a w) (h' γ a w)
  case frameLab t _ h => exact frame_l (ValidLab.typ (sound t)) h
  case exLab t _ h =>
    intro γ a w hw d g
    rw [LTyR.at_ex] at hw
    obtain ⟨b, hb⟩ := hw
    have ih := h (γ, b) a w hb
    rw [RTm.den_wk, probe_wk] at ih
    exact more_wk (ih d g)
  case thenLab h => simpa only [Test, LabTest, More, LTyR.at_seq] using h
  case eqEffectLab _ he _ _ h _ _ => exact change_l rfl he h
  case observe s _ => exact observe_test (ValidReg.typ (sound s))
  case bot => exact fun _ _ hw => hw.elim
  case conseq hp h => exact fun γ w hw => h γ w (hp γ hw)
  case narrowReg sub h => exact fun γ w hw d g => more_sub sub (h γ w hw d g)
  case or h g => exact fun γ w hw => hw.elim (h γ w) (g γ w)
  case exReg h => exact exists_r h
  case thenReg h => simpa only [Test, RegTest, More, LTyR.at_seq] using h
  case frameReg s _ h => exact frame_r (ValidReg.typ (sound s)) h
  case roInv s ro _ _ _ _ =>
    rintro γ w ⟨p, q, ⟨hp, _⟩, _, hj⟩ d _
    exact (not_ro d (((sound s γ).2 .ro ro).1 p hp q w hj)).elim
  case ax h => exact h.elim
  case congLam h => exact ⟨lam_test h.1, lam_test h.2⟩
  case congSletReg s h _ =>
    exact ⟨bind_r h.1 (sound s).1.typ, bind_r h.2 (sound s).2.1.typ⟩
  case congSletLab s h _ =>
    exact ⟨bind_l h.1 (untyped (sound s).1), bind_l h.2 (untyped (sound s).2.1)⟩
  case congObserve s _ => exact ⟨observe_test (sound s).1.typ, observe_test (sound s).2.1.typ⟩
  case ghostAssnObserve eq _ h =>
    cases Assn.ext eq
    exact ⟨h, h⟩
  case symmReg h => exact ⟨h.2, h.1⟩
  case symmLab h => exact ⟨h.2, h.1⟩
  case transReg h g => exact ⟨h.1, g.2⟩
  case transLab h g => exact ⟨h.1, g.2⟩
  case conseqEq he h => exact ⟨fun γ w hw => h.1 γ w (he γ hw), fun γ w hw => h.2 γ w (he γ hw)⟩
  case orEq h g => exact ⟨fun γ w hw => hw.elim (h.1 γ w) (g.1 γ w),
    fun γ w hw => hw.elim (h.2 γ w) (g.2 γ w)⟩
  case exEq h => exact ⟨exists_r h.1, exists_r h.2⟩
  case botEq => exact ⟨fun _ _ hw => hw.elim, fun _ _ hw => hw.elim⟩
  case frameEq s _ h => exact ⟨frame_r (sound s).1.typ h.1, frame_r (sound s).2.1.typ h.2⟩
  case frameEqLab s _ h => exact ⟨frame_l (untyped (sound s).1) h.1, frame_l (untyped (sound s).2.1) h.2⟩
  case subEq he h =>
    exact ⟨fun γ a w hw => h.1 γ a w (he.sound.1 γ a hw), fun γ a w hw => h.2 γ a w (he.sound.1 γ a hw)⟩
  case narrowEq he h =>
    exact ⟨fun γ w hw d g => more_sub he (h.1 γ w hw d g), fun γ w hw d g => more_sub he (h.2 γ w hw d g)⟩
  case narrowEqLab he h =>
    exact ⟨fun γ a w hw d g => more_sub he (h.1 γ a w hw d g),
      fun γ a w hw d g => more_sub he (h.2 γ a w hw d g)⟩
  case effEq he h => simpa only [Test, RegTest, More, LTyR.at_eq_of_set_eq he] using h
  case effEqLab hl hm h => exact ⟨change_l hl hm h.1, change_l hl hm h.2⟩
  case fixUnique h => exact ⟨h.1, fun _ _ _ _ _ g => False.elim g⟩
  all_goals try apply And.intro
  all_goals first | assumption | exact fun _ _ _ _ g => False.elim g | exact fun _ _ _ _ _ g => False.elim g

end SSA.BasePreservation.Invariant.Proofs
