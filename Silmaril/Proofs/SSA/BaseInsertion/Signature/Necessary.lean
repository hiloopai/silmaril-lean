module

public import Silmaril.Proofs.SSA.BaseInsertion.Signature.Probe
public import Silmaril.Proofs.SSA.BaseInsertion.Signature.Sound

/-!
# The exit test through all base inferences

New proof for Neel Krishnaswami's *ssa-v2*. The induction follows
Silmaril's `BasePreservation.Invariant` test. Each base equation
rule preserves the test on both endpoints. Additional equations carry
two typing derivations as premises.
-/

public section

namespace SSA.BaseInsertion.Signature.Proofs

open Nom Ref SepAlg BaseStructure

variable {inv : Prop} {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
  {L L' : LTyR (model N) Γ l} {M M' : LTyR (model N) Γ k} {w : Heap N}
  {t : RTm (model N) Γ l (.lab k)} {r : RTm (model N) Γ l .reg}
  {γ : (model N).env Γ} {A : sig.Ty} {P F : Assn (model N) Γ}

private theorem accepts_wk {a : (model N).ty A} (h : Accepts w (L.wk (A := A)) (γ, a)) : Accepts w L γ := by
  simpa only [Accepts, LTyR.at_wk] using h

private theorem accepts_frame (h : Accepts w L γ) (hf : emp ∈ F.sat γ) : Accepts w (L.star F) γ := by
  obtain ⟨x, hu⟩ := h
  refine ⟨x, ?_⟩
  rw [LTyR.at_star]
  exact ⟨w, emp, hu, hf, join_emp w⟩

private theorem accepts_sub (h : SubD L' L) (g : Accepts w L γ) : Accepts w L' γ := by
  obtain ⟨x, hu⟩ := g
  exact ⟨x, h.sound.1 γ x hu⟩

private theorem frame_r (h : RegTest inv w L r P) : RegTest inv w (L.star F) r (P.star F) := by
  rintro γ ⟨p, q, hp, hq, hj⟩ b g
  obtain ⟨rfl, rfl⟩ := split_emp hj
  exact accepts_frame (h γ hp b g) hq

private theorem frame_l (h : LabTest inv w L t M) : LabTest inv w (L.star F) t (M.star F) := by
  intro γ a hw g
  rw [LTyR.at_star] at hw
  obtain ⟨p, q, hp, hq, hj⟩ := hw
  obtain ⟨rfl, rfl⟩ := split_emp hj
  exact accepts_frame (h γ a hp g) hq

private theorem exists_r {Q : Assn (model N) (A :: Γ)} (h : RegTest inv w L.wk r.wk Q) :
    RegTest inv w L r Q.ex := by
  rintro γ ⟨a, ha⟩ b g
  exact accepts_wk (h (γ, a) ha (barrier_ren r Ren.wk (γ, a) (by rwa [Model.renEnv_wk]))
    (probe_wk w r γ a () g))

private theorem lam_test {s : RTm (model N) (A :: Γ) l .reg} {Q : Assn (model N) (A :: Γ)} {φ : Fx}
    (h : RegTest inv w L.wk s Q) : LabTest inv w L (.lam s) (.arr A Q φ) :=
  fun γ a hw g => accepts_wk (h (γ, a) hw g.1 g.2)

private theorem inhale_test {s : RTm (model N) (A :: Γ) l .reg} {Q : Assn (model N) (A :: Γ)}
    (h : RegTest inv w L.wk s (Q.star F.wk)) : RegTest inv w L (.inhale A Q s) F := by
  rintro γ hf _ ⟨a, ha, b, g⟩
  exact accepts_wk (h (γ, a) ⟨emp, emp, ha, hf, join_emp _⟩ b g)

private theorem change_l (hl : L.set Fx.none = L'.set Fx.none) (hm : M.set Fx.none = M'.set Fx.none)
    (h : LabTest inv w L t M) : LabTest inv w L' t M' := by
  simpa only [LabTest, Accepts, LTyR.at_eq_of_set_eq hl, LTyR.at_eq_of_set_eq hm] using h

private theorem no_barrier {m : Mode} {ε : Fx}
    (d : WithActions (.reg m L r P ε))
    (ro : ε.ro) (hp : emp ∈ P.sat γ) (b : Barrier inv r γ) (hi : inv) : False := by
  rcases b hi with b | ⟨x, f, b⟩
  · exact b (((withActions_sound d γ).2 .ro ro).1 emp hp emp emp (join_emp _))
  · exact b (((red_sound d x γ).2 .ro ro).1 emp hp f f (join_comm (join_emp f)))

private theorem change_r (hl : L.set Fx.none = L'.set Fx.none) (h : RegTest inv w L r P) :
    RegTest inv w L' r P := by
  simpa only [RegTest, Accepts, LTyR.at_eq_of_set_eq hl] using h

private theorem sub_l (sub : SubD M M') (h : LabTest inv w L t M) : LabTest inv w L t M' :=
  fun γ a hw => h γ a (sub.sound.1 γ a hw)

private theorem narrow_l (sub : SubD L' L) (h : LabTest inv w L t M) : LabTest inv w L' t M :=
  fun γ a hw g => accepts_sub sub (h γ a hw g)

private theorem narrow_r (sub : SubD L' L) (h : RegTest inv w L r P) : RegTest inv w L' r P :=
  fun γ hw b g => accepts_sub sub (h γ hw b g)

private theorem app_test {t : RTm (model N) Γ l (.lab (.arr A))} {v u : Tm sig .pure Γ A}
    {Q : Assn (model N) (A :: Γ)} {φ : Fx} (he : (model N).ValEq v u)
    (h : LabTest inv w L t (.arr A Q φ)) : RegTest inv w L (.app t u) (Q.subst v) := by
  intro γ hw _ g
  apply h γ ((model N).val u γ) _ g
  rwa [← he γ]

set_option maxHeartbeats 2500000 in
private theorem test_step {c} {j : Judg (model N) (effects N)}
    (hc : c = .roInv → inv) (d : Step (specs N) (effects N) (fun i => WithActions i ∧ Test inv w i) c j) : Test inv w j := by
  cases d
  case lam h => exact lam_test h.2
  case app h _ _ => exact app_test (fun _ => rfl) h.2
  case inhale h | inhaleTotal h => exact inhale_test h.2
  case subLab h sub => exact sub_l sub h.2
  case narrowLab h sub => exact narrow_l sub h.2
  case meet h h' =>
    intro γ a hw
    rw [LTyR.at_meet] at hw
    exact hw.elim (h.2 γ a) (h'.2 γ a)
  case frameLab h _ => exact frame_l h.2
  case exLab t h =>
    intro γ a hw g
    rw [LTyR.at_ex] at hw
    obtain ⟨b, hb⟩ := hw
    exact accepts_wk (h.2 (γ, b) a hb (probe_wk w t γ b a g))
  case thenLab h _ => simpa only [Test, LabTest, Accepts, LTyR.at_seq] using h.2
  case eqEffectLab h he _ _ => exact change_l rfl he h.2
  case observe h => exact observe_test (ValidReg.typ (withActions_sound h.1))
  case bot => exact fun _ hw => hw.elim
  case conseq h hp => exact fun γ hw => h.2 γ (hp γ hw)
  case narrowReg h sub => exact narrow_r sub h.2
  case or h g => exact fun γ hw => hw.elim (h.2 γ) (g.2 γ)
  case exReg h => exact exists_r h.2
  case thenReg h _ => simpa only [Test, RegTest, Accepts, LTyR.at_seq] using h.2
  case frameReg h _ => exact frame_r h.2
  case roInv s ro _ _ _ =>
    rintro γ ⟨p, q, ⟨hp, _⟩, _, hj⟩ b _
    obtain ⟨rfl, _⟩ := split_emp hj
    exact (no_barrier s.1 ro hp b (hc rfl)).elim
  case symmReg h | symmLab h => exact ⟨h.2.2, h.2.1⟩
  case transReg h g | transLab h g => exact ⟨h.2.1, g.2.2⟩
  case conseqEq h hp => exact ⟨fun γ hw => h.2.1 γ (hp γ hw), fun γ hw => h.2.2 γ (hp γ hw)⟩
  case narrowEq h sub => exact ⟨narrow_r sub h.2.1, narrow_r sub h.2.2⟩
  case orEq h g => exact ⟨fun γ hw => hw.elim (h.2.1 γ) (g.2.1 γ), fun γ hw => hw.elim (h.2.2 γ) (g.2.2 γ)⟩
  case exEq h => exact ⟨exists_r h.2.1, exists_r h.2.2⟩
  case botEq => exact ⟨fun _ hw => hw.elim, fun _ hw => hw.elim⟩
  case frameEq h _ => exact ⟨frame_r h.2.1, frame_r h.2.2⟩
  case effEq h hl => exact ⟨change_r hl h.2.1, change_r hl h.2.2⟩
  case subEq h sub => exact ⟨sub_l sub h.2.1, sub_l sub h.2.2⟩
  case narrowEqLab h sub => exact ⟨narrow_l sub h.2.1, narrow_l sub h.2.2⟩
  case frameEqLab h _ => exact ⟨frame_l h.2.1, frame_l h.2.2⟩
  case effEqLab h hl hm => exact ⟨change_l hl hm h.2.1, change_l hl hm h.2.2⟩
  case congLam h => exact ⟨lam_test h.2.1, lam_test h.2.2⟩
  case congInhale h => exact ⟨inhale_test h.2.1, inhale_test h.2.2⟩
  case congApp h e => exact ⟨app_test (fun _ => rfl) h.2.1, app_test e h.2.2⟩
  case congObserve h =>
    have v := withActions_sound h.1
    exact ⟨observe_test (ValidReg.typ v.1), observe_test (ValidReg.typ v.2.1)⟩
  case fixUnique h g => exact ⟨g.2.1, h.2⟩
  case ghostAssnInhale he h | ghostAssnObserve he h =>
    obtain rfl := Assn.ext he
    exact ⟨h.2, h.2⟩
  case ax _ _ h => exact h.elim
  all_goals
    try casesm* WithActions _ ∧ Test inv w _
    simp only [Test] at *
    try apply And.intro
    all_goals first | assumption | exact fun _ _ _ g => False.elim g

theorem necessary {j : Judg (model N) (effects N)} (d : WithActions j) : Test True w j := by
  induction d with
  | infer s d ih => exact test_step (fun _ => trivial) (step_mono (fun j h => ⟨d j h, ih j h⟩) s)
  | equation _ _ _ hr hs => exact ⟨hr, hs⟩

theorem necessary_noInv {j : Judg (model N) (effects N)}
    (d : On (specs N) (effects N) (· ≠ .roInv) j) : Test False w j :=
  induction_step (fun _ _ hc hs =>
    test_step hc (step_mono (fun _ h => ⟨ofHeap (ofDer (toDer h.1)), h.2⟩) hs)) d

end SSA.BaseInsertion.Signature.Proofs
