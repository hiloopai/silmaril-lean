module

public import Silmaril.Proofs.SSA.BaseInsertion.Probe

/-!
# The exit test through all base inferences

New proof for Neel Krishnaswami's *ssa-v2*. The induction follows
Silmaril's `BasePreservation.Invariant` test. For equations we can
reuse the endpoint typings instead of following the equality rules.
-/

public section

namespace SSA.BaseInsertion.Proofs

open Nom Ref SepAlg SSA.Std BaseStructure Weakening

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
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

private theorem frame_r (h : RegTest w L r P) : RegTest w (L.star F) r (P.star F) := by
  rintro γ ⟨p, q, hp, hq, hj⟩ b g
  obtain ⟨rfl, rfl⟩ := split_emp hj
  exact accepts_frame (h γ hp b g) hq

private theorem frame_l (h : LabTest w L t M) : LabTest w (L.star F) t (M.star F) := by
  intro γ a hw g
  rw [LTyR.at_star] at hw
  obtain ⟨p, q, hp, hq, hj⟩ := hw
  obtain ⟨rfl, rfl⟩ := split_emp hj
  exact accepts_frame (h γ a hp g) hq

private theorem exists_r {Q : Assn (model N) (A :: Γ)} (h : RegTest w L.wk r.wk Q) :
    RegTest w L r Q.ex := by
  rintro γ ⟨a, ha⟩ b g
  exact accepts_wk (h (γ, a) ha (barrier_ren r Ren.wk (γ, a) (by rwa [Model.renEnv_wk]))
    (probe_wk w r γ a () g))

private theorem lam_test {s : RTm (model N) (A :: Γ) l .reg} {Q : Assn (model N) (A :: Γ)} {φ : Fx}
    (h : RegTest w L.wk s Q) : LabTest w L (.lam s) (.arr A Q φ) :=
  fun γ a hw g => accepts_wk (h (γ, a) hw g.1 g.2)

private theorem inhale_test {s : RTm (model N) (A :: Γ) l .reg} {Q : Assn (model N) (A :: Γ)}
    (h : RegTest w L.wk s (Q.star F.wk)) : RegTest w L (.inhale A Q s) F := by
  rintro γ hf _ ⟨a, ha, b, g⟩
  exact accepts_wk (h (γ, a) ⟨emp, emp, ha, hf, join_emp _⟩ b g)

private theorem change_l (hl : L.set Fx.none = L'.set Fx.none) (hm : M.set Fx.none = M'.set Fx.none)
    (h : LabTest w L t M) : LabTest w L' t M' := by
  simpa only [LabTest, Accepts, LTyR.at_eq_of_set_eq hl, LTyR.at_eq_of_set_eq hm] using h

private theorem no_barrier {m : Mode} {ε : Fx}
    (d : Der (Weakening.specs N) (HeapTypicality.effects N) (.reg m L r P ε))
    (ro : ε.ro) (hp : emp ∈ P.sat γ) (b : Barrier r γ) : False := by
  rcases b with b | ⟨x, f, b⟩
  · exact b (((Weakening.sound d γ).2 .ro ro).1 emp hp emp emp (join_emp _))
  · exact b (((Weakening.sound (redirect_der d x) γ).2 .ro ro).1 emp hp f f (join_comm (join_emp f)))

set_option maxHeartbeats 600000 in
theorem necessary {j : Judg (model N) (HeapTypicality.effects N)}
    (d : Der (Weakening.specs N) (HeapTypicality.effects N) j) : Test w j := by
  induction d
  all_goals try assumption
  case lam ih => exact lam_test ih
  case app ih => exact fun γ hw _ g => ih γ _ hw g
  case inhale ih | inhaleTotal ih => exact inhale_test ih
  case subLab sub h => exact fun γ a hw => h γ a (sub.sound.1 γ a hw)
  case narrowLab sub h => exact fun γ a hw g => accepts_sub sub (h γ a hw g)
  case meet h h' =>
    intro γ a hw
    rw [LTyR.at_meet] at hw
    exact hw.elim (h γ a) (h' γ a)
  case frameLab h => exact frame_l h
  case exLab t _ h =>
    intro γ a hw g
    rw [LTyR.at_ex] at hw
    obtain ⟨b, hb⟩ := hw
    exact accepts_wk (h (γ, b) a hb (probe_wk w t γ b a g))
  case thenLab h => simpa only [Test, LabTest, Accepts, LTyR.at_seq] using h
  case eqEffectLab _ he _ _ h _ _ => exact change_l rfl he h
  case observe s _ => exact observe_test (ValidReg.typ (Weakening.sound s))
  case bot => exact fun _ hw => hw.elim
  case conseq hp h => exact fun γ hw => h γ (hp γ hw)
  case narrowReg sub h => exact fun γ hw b g => accepts_sub sub (h γ hw b g)
  case or h g => exact fun γ hw => hw.elim (h γ) (g γ)
  case exReg h => exact exists_r h
  case thenReg h => simpa only [Test, RegTest, Accepts, LTyR.at_seq] using h
  case frameReg h => exact frame_r h
  case roInv s ro _ _ _ _ =>
    rintro γ ⟨p, q, ⟨hp, _⟩, _, hj⟩ b _
    obtain ⟨rfl, _⟩ := split_emp hj
    exact (no_barrier s ro hp b).elim
  all_goals first | exact trivial | exact fun _ _ _ g => False.elim g

end SSA.BaseInsertion.Proofs
